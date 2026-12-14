/-
Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
Trace the entire dependency graph, then replay the assembly and project proofs.
-/
import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

def targets : Array Name := #[
  `EvenBeta.algebraic_independence, `EvenBeta.algebraic_independence_qbar,
  `EvenBeta.algebraic_independence_mzv, `EvenBeta.transcendental_beta,
  `EvenBeta.transcendental_even, `EvenBeta.direct_all_even,
  `EvenBeta.direct_all_independent, `EvenBeta.joint_all, `EvenBeta.stable_all,
  `EvenBeta.independent_div, `EvenBeta.normalized_independent,
  `EvenBeta.normalized_transcendental, `EvenBeta.normalized_joint]

def report (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def collect (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial {n}"
    seen := seen.insert n ci
    if seen.size % 50000 == 0 then report s!"visited {seen.size}"
    match ci with
    | .axiomInfo _ =>
      report s!"axiom {n}"
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
    | .inductInfo val => todo := todo ++ val.all.toArray
    | .quotInfo _ => todo := todo.push `Eq
    | _ => pure ()
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  return seen

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [root] := args | throw <| IO.userError "expected the pinned OpenAI/math checkout"
  let dir := System.FilePath.mk root / "lean/OAI/NumberTheory/Transcendence/Proofs"
  let mut base : Array Import := #[]
  let mut seen : NameSet := {}
  for f in ["CurvePeriodFoundations", "GeometricComparisons", "LogarithmIndependence",
      "PeriodComparisonEstimates", "PolynomialApproximation", "GeometricPeriodFields",
      "ZetaAndExponentials", "HoffmanBasis", "PeriodsAndApproximation", "CommonPeriodFields"] do
    for line in (← IO.FS.readFile (dir / (f ++ ".lean"))).splitOn "\n" do
      let words := (line.splitToList (·.isWhitespace)).filter (!·.isEmpty)
      let some s := (words.dropWhile (· != "import"))[1]? | continue
      if !s.startsWith "OAI." || s.startsWith "OAI.NumberTheory.Transcendence.Proofs." then
        continue
      if !seen.contains s.toName then
        seen := seen.insert s.toName
        base := base.push {module := s.toName}
  let imports : Array Import := #[{module := `EvenBeta}, {module := `BetaDirect},
    {module := `JointFull}, {module := `Normalized}]
  report s!"loading {base.size} upstream imports before assembly"
  let (_, s) ← (importModulesCore base).run
  let fresh ← finalizeImport s base {} 0 false false
  for m in fresh.header.moduleNames do
    if Name.isPrefixOf `OAI.NumberTheory.Transcendence.Proofs m then
      throw <| IO.userError s!"unexpected assembly in base {m}"
    unless #[`OAI, `Init, `Lean, `Std, `Mathlib, `Batteries, `Qq, `Aesop, `Plausible, `ProofWidgets,
        `ImportGraph, `LeanSearchClient, `Cli].contains m.getRoot do
      throw <| IO.userError s!"unexpected module in base {m}"
  report "loading final modules"
  let (_, t) ← (importModulesCore imports).run s
  let env ← finalizeImport t imports {} 0 false false
  let decls ← collect env targets
  report s!"found {decls.size} declarations reachable from {targets.size} targets"
  let mut extra : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in decls do
    match fresh.find? n with
    | some old =>
      unless old.type == ci.type && old.levelParams == ci.levelParams &&
          old.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
        throw <| IO.userError s!"changed base declaration {n}"
    | none => extra := extra.insert n ci
  for n in targets do
    unless extra.contains n do throw <| IO.userError s!"base contains target {n}"
  let upstream := #[`OAI.NumberTheory.Transcendence.MixedTate.DirichletOverOne.assembled,
    `OAI.NumberTheory.Transcendence.MixedTate.PolylogVelocityTheorem.assembled,
    `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled]
  for n in upstream do
    unless extra.contains n do throw <| IO.userError s!"missing assembly {n}"
  report s!"replaying {extra.size} reachable assembly and project declarations"
  let checked ← fresh.toKernelEnv.replay extra
  for n in upstream ++ targets do
    let some (.thmInfo ci) := checked.find? n | throw <| IO.userError s!"missing theorem {n}"
    unless ci.type == decls[n]!.type do throw <| IO.userError s!"type changed {n}"
    report s!"checked {n}"
  report "PASS kernel replay of assembly and project proofs"
