"""Replay the Lean checks in a clean, pinned mathlib project.
Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
See LEAN.md. There are no synthesized declarations or placeholder modules.
"""
from pathlib import Path
import argparse, hashlib, os, re, subprocess as sp, sys

OAI = '0a7d702ba75db81ba09de7600adeefcd637588c1'
ML = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
PREFIX = 'OAI.NumberTheory.Transcendence.'
ROOT = Path(__file__).resolve().parent
STAGES = [
    ('core', 'MixedTate.Dirichlet.Over', ['EvenBetaCore','RankTwo','EvenBetaOver']),
    ('statement', 'MixedTate.OverOne', ['EvenBetaOne']),
    ('quarter', 'Shared.CDer', ['QuarterTurn']),
    ('roots', 'Shared.CDer', ['TwoRoots']),
    ('orbit', 'Shared.CDer', ['Orbit']),
    ('joint', 'MixedTate.OverOne', ['Joint']),
    ('path', 'MixedTate.Dirichlet.Li', ['PathBeta']),
    ('hodge', 'Geo.Deligne.AlgHodge', ['GeoCheck']),
    ('direct', 'MixedTate.Dirichlet.Velocity', ['AtI']),
    ('velocity', 'MixedTate.Dirichlet.Proof', ['EvenBetaVelocity']),
    ('comparison', 'Deep.Absolute.PPBatch', ['ComparisonCheck','BetaCertificate']),
    ('full', 'Proofs.CommonPeriodFields', ['EvenBeta','BetaDirect','JointFull','Normalized']),
]
ALLOWED = {'propext','Classical.choice','Quot.sound'}
def check_report(src, log):
    if re.search(r'\bsorryAx\b|declaration uses .sorry.',log):
        raise ValueError('Unresolved proof in '+src.name)
    names = re.findall(r'(?m)^#print axioms (\S+)',src.read_text(encoding='utf8'))
    if not names:
        raise ValueError('No axiom checks in '+src.name)
    for name in names:
        match = re.search(re.escape("'"+name+"'")+r'\s+depends on axioms:\s*\[([^\]]*)\]',log)
        if not match:
            raise ValueError('Missing report for '+name)
        extra = {a.strip() for a in match[1].split(',')} - ALLOWED
        if extra:
            raise ValueError(f'{name} depends on {extra}')
    return len(names)

def lock_build(out):
    lock=(out/'writer.lock').open('a+b')
    try:
        lock.seek(0)
        if os.name=='nt':
            import msvcrt
            msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
        else:
            import fcntl
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    except OSError as exc:
        lock.close()
        raise SystemExit(f'Cannot acquire the build lock in {out}: {exc}')
    return lock

def stamp(o, key):
    # All pinned OAI modules in this build use Lean's module system.
    h=hashlib.sha256(key.encode())
    for suffix in ('.olean','.olean.private','.olean.server','.ir','.ir.sig','.log'):
        try:
            data=o.with_suffix(suffix).read_bytes()
        except FileNotFoundError:
            return None
        if not data and suffix!='.log':
            return None
        h.update(hashlib.sha256(data).digest())
    return h.hexdigest()

def commit_stamp(o, key):
    result=stamp(o,key)
    if not result:
        raise ValueError('Incomplete Lean output for '+str(o))
    tmp=o.with_suffix('.verified.tmp')
    tmp.write_text(result,encoding='ascii')
    tmp.replace(o.with_suffix('.verified'))
    return result

def git(repo,*args):
    return sp.check_output(['git','-C',str(repo),*args]).decode().strip()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stage', choices=[s[0] for s in STAGES])
    p.add_argument('upstream',type=Path,help='openai/math checkout, with lean/OAI/NumberTheory')
    p.add_argument('--plan',action='store_true',help='only check source hashes and print Mathlib cache targets')
    p.add_argument('--out',type=Path,default=Path('.beta-build'))
    args=p.parse_args()
    up=args.upstream.resolve()
    if git(up,'rev-parse','HEAD') != OAI or git('.','rev-parse','HEAD') != ML:
        raise SystemExit('Expected the exact commits in LEAN.md. Run from the mathlib checkout.')
    base=up/'lean'
    hashes={}
    for line in git(up,'ls-tree','-r',OAI,'--','lean/OAI/NumberTheory').splitlines():
        obj,path=line.split('\t',1)
        hashes[path]=obj.split()[2]
    out=args.out.resolve()
    compact=os.environ.get('BETA_COMPACT') == '1'
    if compact:
        out=out/'compact-v3'
        from compact import patches, rewrite
    def proof_source(path):
        before="""  rw [dRFunit, dRinc, unit_naturality, LogToD, dRunit, restrict_fullUnit]
  rfl"""
        after="""  exact (unit_naturality ((LogOpen K).comp (Loginc K p))).trans
    ((Cx.NatX.comp_assoc (Deligne.unit (restrictBasis (N K))) (LogOpen K) (Loginc K p)).symm.trans
      (congrArg (fun u => (Cx.NatX.comp u (LogOpen K)).comp (Loginc K p))
        (restrict_fullUnit (N K)).symm))"""
        data=(base/path).read_bytes().replace(b'\r\n',b'\n')
        if hashlib.sha256(data).hexdigest()!='70147bad451dd6b17559d2fcc24147fec3632a915a356ff7c741649feb1219fc':
            raise ValueError('Unexpected AlgHodge input')
        data=data.replace(before.encode(),after.encode(),1)
        if hashlib.sha256(data).hexdigest()!='7a881d96501f900898caef535326204fd7029bedf542baabfcd84579437a7bc0':
            raise ValueError('Unexpected AlgHodge proof')
        work=out/'proof-source'
        (work/path).parent.mkdir(parents=True,exist_ok=True)
        (work/path).write_bytes(data)
        return work
    def compact_source(path,config):
        original,modified,before,after=config
        data=(base/path).read_bytes().replace(b'\r\n',b'\n')
        if hashlib.sha256(data).hexdigest()!=original:
            raise ValueError('Unexpected input '+str(path))
        data=rewrite(data,before,after)
        if hashlib.sha256(data).hexdigest()!=modified:
            raise ValueError('Unexpected refactoring '+str(path))
        work=out/'proof-source'
        (work/path).parent.mkdir(parents=True,exist_ok=True)
        (work/path).write_bytes(data)
        return work
    modules={}
    cache=set()
    def visit(name):
        if name.startswith('Mathlib'):
            cache.add(name)
            return
        if name in modules or name.startswith('Lean'):
            return
        if not name.startswith('OAI.'):
            raise ValueError('Unexpected dependency '+name)
        path=Path(name.replace('.','/')+'.lean')
        data=(base/path).read_bytes().replace(b'\r\n',b'\n')
        h=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        if h!=hashes.get('lean/'+path.as_posix()):
            raise ValueError('Unpinned source '+str(path))
        for n in imports(data.decode('utf8')):
            visit(n)
        modules[name]=path
    def imports(text):
        return re.findall(r'(?m)^(?:public |private |meta |all )*import (?:all )?([^\s/]+)',text)
    steps=[]
    for label,mod,local in STAGES:
        visit(PREFIX+mod)
        for f in local:
            for n in imports((ROOT/(f+'.lean')).read_text(encoding='utf8')):
                if not n.startswith(('EvenBeta','RankTwo','QuarterTurn','TwoRoots','AtI','Orbit','Joint','PathBeta','BetaDirect')):
                    visit(n)
        steps.append((label,len(modules),local))
        if args.stage==label:
            break
    if args.plan:
        print(' '.join(sorted(cache)))
        return
    version=sp.check_output(['lean','--version']).decode().strip()
    print(version,flush=True)
    if 'version 4.34.1,' not in version:
        raise SystemExit('Expected Lean 4.34.1')
    if not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run via lake env from the pinned mathlib project')
    # A dedicated output folder prevents an old olean from masking a failed build.
    out.mkdir(parents=True,exist_ok=True)
    os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ['LEAN_PATH']
    writer=lock_build(out)
    verified={}
    def compile_file(cwd,path,local=False):
        o=out/path.with_suffix('.olean')
        done=o.with_suffix('.verified')
        o.parent.mkdir(parents=True,exist_ok=True)
        if compact and not local and path.as_posix()=='OAI/NumberTheory/Transcendence/Geo/Deligne/AlgHodge.lean':
            cwd=proof_source(path)
        if compact and not local:
            k=path.as_posix().removeprefix('OAI/NumberTheory/Transcendence/')
            if k in patches:
                cwd=compact_source(path,patches[k])
        if not local:
            data=(cwd/path).read_bytes().replace(b'\r\n',b'\n')
            dep=[verified[modules[n]] for n in imports(data.decode('utf8')) if n.startswith('OAI.')]
            key='|'.join([OAI,ML,version,path.as_posix(),hashlib.sha256(data).hexdigest(),*dep])
            if done.is_file():
                actual=stamp(o,key)
                if actual and done.read_bytes()==actual.encode():
                    verified[path]=actual
                    return 0
                done.unlink()
            print('Building '+str(path),flush=True)
        cmd=['lean']+([] if local else ['-DautoImplicit=false'])+['-o',str(o),str(path)]
        if os.environ.get('BETA_SERIAL') == '1':
            cmd[1:1]=['-j1','-DElab.async=false']
        if os.environ.get('BETA_MEMORY_MB'):
            cmd.insert(1,'-M'+str(int(os.environ['BETA_MEMORY_MB'])))
        if os.environ.get('BETA_HEARTBEATS'):
            cmd.insert(1,'-DmaxHeartbeats='+str(int(os.environ['BETA_HEARTBEATS'])))
        result=sp.run(cmd,cwd=cwd,stdout=sp.PIPE,stderr=sp.STDOUT)
        log=result.stdout.decode('utf8',errors='replace')
        o.with_suffix('.log').write_text(log,encoding='utf8')
        if result.returncode or local:
            print(log,flush=True)
        result.check_returncode()
        if not o.exists() or re.search(r'\bsorryAx\b|declaration uses .sorry.',log):
            raise ValueError('Check failed for '+str(path))
        if local:
            return check_report(cwd/path,log)
        verified[path]=commit_stamp(o,key)
        return 0
    if compact:
        print('BETA_COMPACT=1: Geo.dRinc_unit and compact.py, isolated output',flush=True)
    start=0
    tests=0
    for label,end,local in steps:
        for i,path in enumerate(list(modules.values())[start:end],start+1):
            print(f'[{i}/{len(modules)}] {path}',flush=True)
            compile_file(base,path)
        start=end
        for f in local:
            tests+=compile_file(ROOT,Path(f+'.lean'),True)
        print(f'PASS {label}, {tests} cumulative axiom reports',flush=True)
if __name__=='__main__':
    main()
