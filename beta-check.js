// beta-check.js | Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
// Verify all finite cases using only BigInt arithmetic. ES2020 or newer.
// Run: node beta-check.js     or: node beta-check.js --json
// The proof of the infinite tail is in the accompanying note.
"use strict";

// First evaluation. Group the Euler terms by odd denominator before rounding.
const genOne=(n,N,D)=>{
const L=N+40,S=1n<<BigInt(L),Q=1n<<BigInt(N);
let b=0n,a=S,c=1n;
for(let j=0;j<L;j++){
 a-=c;
 b+=(j%2===0?1n:-1n)*(a/BigInt(2*j+1)**BigInt(2*n));
 c=c*BigInt(L-j)/BigInt(j+1);
}
let err=BigInt(L+1),q=[Q];
if(b<=err||b+err>=S)throw Error("interval");
for(let j=1;j<=D;j++){
 const lo=(b-err)**BigInt(j)*Q/(S**BigInt(j)),hi=(b+err)**BigInt(j)*Q/(S**BigInt(j));
 if(lo!==hi)throw Error("rounding");
 q.push(lo)
}
return q
};
const genThree=(N,ss=[2,4,6])=>{
const L=N+40,S=1n<<BigInt(L),Q=1n<<BigInt(N);
let b=ss.map(()=>0n);
let a=S,c=1n;
for(let j=0;j<L;j++){
 a-=c;
 for(let k=0;k<ss.length;k++) b[k]+=(j%2===0?1n:-1n)*(a/BigInt(2*j+1)**BigInt(ss[k]));
 c=c*BigInt(L-j)/BigInt(j+1);
}
let err=BigInt(L+1);
if(b.some(x=>x<=err||x+err>=S))throw Error('interval');
let q=[Q];
function add(i,j){
 const lo=(b[i]-err)*(j<0?S:b[j]-err), hi=(b[i]+err)*(j<0?S:b[j]+err);
 if(lo*Q/(S*S)!==hi*Q/(S*S))throw Error("rounding");
 q.push(lo*Q/(S*S));
}
for(let i=0;i<ss.length;i++)add(i,-1);
for(let i=0;i<ss.length;i++)for(let j=i;j<ss.length;j++)add(i,j);
return q;
};

// Candidate search only. Row operations keep B times the transpose of W equal to Q I.
// No convergence theorem or quality guarantee for lattice reduction is used.
const search=(q,delta=3n,dem=4n)=>{
const D=q.length,Q=q[0],mat=f=>Array.from({length:D},(_,i)=>Array.from({length:D},(_,j)=>f(i,j)));
let B=mat((i,j)=>j===0?q[i]:i===j?1n:0n),W=mat((i,j)=>i===0?(j===0?1n:-q[j]):(i===j?Q:0n));
let G=mat(()=>0n),det=[];
let d=i=>i<0?1n:det[i];
for(let i=0;i<D;i++)for(let j=0;j<=i;j++){
 let u=q[i]*q[j]+(i===j&&j>0?1n:0n);
 for(let t=0;t<j;t++)u=(u*d(t)-G[i][t]*G[j][t])/d(t-1);
 if(i===j) det[i]=u;else G[i][j]=u
}
let count=0;
function red(k,j){
 let a=G[k][j],b=d(j);
 if(2n*a<=b&&-2n*a<=b)return;
 let r=(a+(a>0?b/2n:-b/2n))/b;
 for(let i=0;i<D;i++){B[k][i]-=r*B[j][i];W[j][i]+=r*W[k][i]}
 for(let i=0;i<j;i++)G[k][i]-=r*G[j][i];
 G[k][j]-=r*b
}
for(let k=1;k<D;){
 if(++count>300000)throw Error("large count");
 let j=k-1; red(k,j);
 let u=G[k][j],a=d(k-2),b=d(j),c=d(k),t=a*c+u*u;
 if(dem*t>=delta*b*b){
   for(let i=j-1;i>=0;i--)red(k,i);
   k++;
 }else{
   [B[k],B[j]]=[B[j],B[k]];[W[k],W[j]]=[W[j],W[k]];
   for(let i=0;i<j;i++) [G[k][i],G[j][i]]=[G[j][i],G[k][i]];
   for(let i=k+1;i<D;i++){
    const x=G[i][j], y=G[i][k];
    G[i][k]=(c*x-u*y)/b;G[i][j]=(u*x+a*y)/b
   }
   det[j]=t/b;k=Math.max(1,j)
 }
}
for(let i=0;i<D;i++)for(let j=0;j<D;j++) if(B[i].reduce((s,x,k)=>s+x*W[j][k],0n)!==(i===j?Q:0n))throw Error("orthogonal");
return W.map(r=>r[0].toString());
};

// Re-evaluate from finite differences. Reconstruct the dual rows modulo Q
// using only their first entries. Check the row inequalities and Bareiss determinant.
const verify=(N,ss,exps,ks,H,first)=>{
const L=N+40,Q=1n<<BigInt(N),S=1n<<BigInt(L),E=BigInt(2*L+1),d=exps.length;
const abs=x=>x<0n?-x:x;
const b=ss.map(s=>{
  const f=Array.from({length:L},(_,i)=>S/(BigInt(2*i+1)**BigInt(s)));
  let v=0n;
  for(let j=0;j<L;j++){
    v+=f[0]/(1n<<BigInt(j+1));
    for(let i=0;i<L-j-1;i++) f[i]-=f[i+1];
  }
  if(v<=E||v+E>=S)throw Error("interval");
  return v;
});
let q=exps.map(a=>{
 const cut=t=>a.reduce((y,r,k)=>y*((b[k]+t)**BigInt(r)),Q) >> BigInt(L*a.reduce((x,y)=>x+y,0));
 if(cut(E)!==cut(-E))throw Error("floor");
 return cut(-E)
});
if(q[0]!==Q||ks.length!==d||first.length!==d)throw Error("size");
if(q.some((x,i)=>x!==first[i]))throw Error("the two integer evaluations disagree");
const centered=x=>{let y=(x%Q+Q)%Q;return y>=Q/2n?y-Q:y};
let W=ks.map(k=>[BigInt(k),...q.slice(1).map(u=>centered(-BigInt(k)*u))]);
let C=0n;
for (const row of W){
 let v=BigInt(d)*abs(row[0])+row.slice(1).map(abs).reduce((a,b)=>a+b,0n);
 if(v*H>=Q)throw Error("height");
 if(v>C)C=v;
}
let previous=1n;
for(let j=0;j<d;j++){
  const i=W.findIndex((r,i)=>i>=j&&r[j]!==0n);if(i===-1)throw Error("rank");
  [W[i],W[j]]=[W[j],W[i]];
  const u=W[j][j];
  for(let r=j+1;r<d;r++){
    for(let k=j+1;k<d;k++){
      const z=W[r][k]*u-W[r][j]*W[j][k];
      if(z%previous!==0n)throw Error("not divisible");
      W[r][k]=z/previous;
    }
    W[r][j]=0n
  }
  previous=u;
}
if(abs(previous)!==Q**BigInt(d-1))throw Error("det");
return {max:((Q-1n)/C).toString(),c:C.toString(),head:q[1].toString().slice(0,14),detPower:N*(d-1)};
};

const one=[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]];
const three=[[0,0,0],[1,0,0],[0,1,0],[0,0,1],[2,0,0],[1,1,0],[1,0,1],[0,2,0],[0,1,1],[0,0,2]];
const h=10n**25n;
function ensure(ok,msg){if(!ok)throw Error(msg)}
// Arithmetic thresholds in the two proofs by estimation.
ensure(2n**12n*h<3n**60n,"one tail");
ensure(48n*7n**20n<9n**20n,"Lagrange remainder");
ensure(872n*49n**4n*h*21n**460n<=25n**460n,"triple tail");
const primes=[3n,5n,7n];
for(const p of primes){
 let den=1n;
 for(const v of primes)if(p!==v)den*=p>v?p*p-v*v:v*v-p*p;
 ensure(p**4n<=3n*den,"Lagrange bound");
}
const idx=[1n,3n,5n,7n,9n,15n,21n,25n,35n,49n];
for(let j=1;j<idx.length;j++)ensure(25n*idx[j-1]<=21n*idx[j],"product gap");

const results=[];
function run(n,N,exps,H){
 const single=exps===one;
 const ss=single?[2*n]:[2*n,2*n+2,2*n+4];
 const q=single?genOne(n,N,10):genThree(N,ss);
 const ks=search(q,9n,10n);
 const check=verify(N,ss,exps,ks,H,q);
 results.push({n,N,ss,H:H.toString(),ks,capacity:check.max,detPower:check.detPower});
}
for(let n=1;n<=29;n++)run(n,1024,one,h);
for(let n=1;n<=229;n++)run(n,Math.max(1120,Math.ceil(45*n/4)+224),three,h);
run(1,3424,three,10n**100n);
function minimum(a,b){
 const v=results.slice(a,b).reduce((x,y)=>BigInt(x.capacity)<BigInt(y.capacity)?x:y);
 return [b-a,v.n,v.capacity];
}
ensure(results.length===259,"count");
const stats=[minimum(0,29),minimum(29,258),minimum(258,259)];
if(typeof process!=="undefined" && process.argv.includes("--json")){
 console.log(JSON.stringify(results));
}else{
 console.log("PASS 259",JSON.stringify(stats));
}
