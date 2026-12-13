"""Low-memory variants. OpenAI/math originals under Apache-2.0.
Changes by Han Yuxiang and Mao Zhimou, with assistance from ChatGPT 6.3 Astra.
The first two fields are SHA256 of the original and modified LF source.
"""
patches = {
    'Deep/Absolute/PPModel.lean': (
        '5aed967aeae5375773efb963f3f9822776076dd13d89cd11b909722203a63978',
        '5332f2dea523303c902cad2e58a56109150c51caecdb6e37ccaeef77e37b958a',
        """def snView :
    (coeffs (X ⋙ snF p)).hcell Y i ≃+
      Piece.H X Y i (Log (Qpbar p)) :=
  Piece.view X Y i (coeffs (snF p))""",
        """def snViewAux {S : LogSch} {I : Type*} [Category* I] (F : I ⥤ LogFam S)
    (A : J ⥤ I) (B : Cell J) (k : ℤ) :
    (coeffs (A ⋙ F)).hcell B k ≃+
      Piece.H A B k (LogFam.eval DiffSpace.derived F) :=
  Piece.view A B k (coeffs F)

def snView :
    (coeffs (X ⋙ snF p)).hcell Y i ≃+
      Piece.H X Y i (Log (Qpbar p)) :=
  snViewAux (snF p) X Y i"""),
    'Deep/Absolute/WeaveEt.lean': (
        '650dee46d464061c91f263ca017cc2eb8915ebdd804466da694bdfd107b3d01c',
        '960aaf033dffa4c23529c8c80558c71939fc7bb7ce8334f907d36d8863e0b037',
        """lemma pay_morph : Morph (periodsZOps p) (periodsOps p)
    (fun L _ _ => (pay L).toAddMonoidHom) where
  res h g f x := by
    change pay _ (tensorCoeff (pushPC h _ g) _) = _
    rw [pushPC, tensorCoeff_comp, pay_lower]
    exact congrArg (tensorCoeff (BT.lower h)) (pay_along g f x)
  shift h x := pay_shift h x
  cross h x y := pay_cross h x y""",
        """lemma shift_square {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module R A] [Module R B] [Module T A] [Module T B] [Module T C] [Module T D] [Module S C] [Module S D]
    (f : A →ₗ[R] B) (g : C →ₗ[S] D) (a : A →ₗ[T] C) (b : B →ₗ[T] D)
    (h : ∀ x, b (f x) = g (a x)) (x : A) :
    b.toAddMonoidHom (f.toAddMonoidHom x) = g.toAddMonoidHom (a.toAddMonoidHom x) :=
  h x

lemma pay_morph : Morph (periodsZOps p) (periodsOps p)
    (fun L _ _ => (pay L).toAddMonoidHom) where
  res h g f x := by
    change pay _ (tensorCoeff (pushPC h _ g) _) = _
    rw [pushPC, tensorCoeff_comp, pay_lower]
    exact congrArg (tensorCoeff (BT.lower h)) (pay_along g f x)
  shift {L X s j i} h x :=
    shift_square (T := ℤ_[p]) ((X.shiftETZX (SFT.forget _) p h).toLinearMap.baseChange (PC p L))
      ((X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange (TC p L))
      (pay (X := X.shift s) (i := i) L) (pay (X := X) (i := j) L) (pay_shift h) x
  cross h x y := pay_cross h x y"""),
    'Deep/Absolute/PPBatch.lean': (
        '3b09ac70d2910ffb12b1c9e7c581c84de1252bbce427cd29623f4e367d96597a',
        'a3ec57db016e7119283ea31bc83106a2750ac80480a6aecccb0c127adb9743ad',
        """lemma batch_morph (n : ℕ) :
    Morph (periodsZOps p) (vAct p n).ops (batch p n) where
  shift h x := (PM.shift_period p (fine _) n (baseO p) h x).symm""",
        """lemma batch_shift_square {R : Type*} [CommRing R]
    {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module R A] [Module R B]
    (f : A →ₗ[R] B) (g : C ≃+ D) (a : A →+ C) (b : B →+ D)
    (h : ∀ x, g (a x) = b (f x)) (x : A) :
    b (f.toAddMonoidHom x) = g.toAddMonoidHom (a x) :=
  (h x).symm

lemma batch_morph (n : ℕ) :
    Morph (periodsZOps p) (vAct p n).ops (batch p n) where
  shift {L X d j i} h x :=
    batch_shift_square ((X.shiftETZX (SFT.forget _) p h).toLinearMap.baseChange (PC p L))
      (X.HShift (V p n L).cdga.cx.Rsections h)
      (batch p n L (X.shift d) i) (batch p n L X j)
      (PM.shift_period p (fine L) n (baseO p) h) x"""),
    'Deep/Absolute/PPOmegaAction.lean': (
        '5f21f6e356de98a0829ffaedbdc5bdd422fc8cef38fbd263d593fefd0dbff9cc',
        '80b327d63dec19465f6e10faa061cfc4a129ed6395b344424f5b1fefe6f61acd',
        None, [
            (67, 82, None),
            (85, 97, None),
        ]),
    'Deep/Absolute/ComparisonProof.lean': (
        'aa7c230fbe0a1d88af1d58d99416f50177486fe725bfec0c7b4470ee38459759',
        '0b3313215eaf6619c6c7e97137f5bef9e55d1605057c318de56d09a44962b573',
        None, [
            (20, 20, """private lemma cut_transfer {J : Type*} [Category* J]
    {A B A' B' : Jᵒᵖ ⥤ Cx.{0}} {T : Jᵒᵖ ⥤ Cx} (ea : A = A') (eb : B = B')
    (f : Cx.NatX B' T) {u : Cx.NatX A B} {v : Cx.NatX A' B'}
    (e : HEq u v) (h : f.comp v = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T) eb) f).comp u = 0 := by
  subst A' B'
  cases eq_of_heq e
  exact h

private lemma cut_hyper_heq {J : Type*} [Category* J]
    {A B : DiffSpace.SheafTheory} (u : A.Hom B) (X : J ⥤ DiffSpace) :
    HEq (u.hyper.eval X) (u.hom.pre X).rg := HEq.rfl
"""),
            (25, 27, """      ((S.cut d).ι.hyper.eval X) = 0 :=
  cut_transfer ((S.cut d).sh.hyper_eval X) (S.hyper_eval X) f
    (cut_hyper_heq (S.cut d).ι X) h
"""),
            (84, 86, """  f.of_rg (Int.castRingHom _) (Int.castRingHom _)
    (fun _ _ _ _ m => HEq m f.coeffArrow.rg) HEq.rfl
"""),
            (159, 165, """universe wv
private lemma view_heq_aux {A : Type*} {B D : Type wv} [Add A] [a : Add B] [d : Add D]
    {f : A ≃+ B} {g : A ≃+ D}
    (hb : B = D) (had : HEq a d) (hf : HEq f g) (x : A) : HEq (f x) (g x) := by
  subst D
  cases eq_of_heq had
  cases eq_of_heq hf
  rfl

private lemma hAdd_heq {I : Type*} [Category* I]
    (G : J ⥤ I) {U V : Iᵒᵖ ⥤ Cx.{0}} (e : U = V) :
    HEq (inferInstance : Add (H G Y i U)) (inferInstance : Add (H G Y i V)) := by
  subst V
  exact HEq.rfl

private lemma view_heq {I : Type*} [Category* I] {S : LogSch}
    (G : J ⥤ I) (F : I ⥤ LogFam S) :
    HEq (snViewAux F G Y i) (view G Y i (LogFam.coeffs F)) := HEq.rfl

private lemma differentialView_heq {I : Type*} [Category* I] {S : LogSch}
    (G : J ⥤ I) (F : I ⥤ LogFam S)
    (x : ((LogFam.coeffs F).pre G).hcell Y i) :
    HEq (snViewAux F G Y i x) x := by
  refine HEq.trans (view_heq_aux (f := snViewAux F G Y i) (g := view G Y i (LogFam.coeffs F))
    (congrArg (fun R => (H G Y i R : Type _)) (LogFam.DR_eq F))
    (hAdd_heq Y G (i := i) (LogFam.DR_eq F)) (view_heq Y G F) x) ?_
  exact HEq.rfl
"""),
            (172, 174, """  differentialView_heq Y X (snF p) x
"""),
        ]),
    'Deep/Frob/Special.lean': (
        '1ed06ec4f7882dee008132eeab27323de775f41c5090b3415dca63e7667d623d',
        'fdd1f3acad6832cfc9315e474d8462c1acfd09085e8a9aef9e55223e6217d4e5',
        None, [
            (443, 443, """def cupPairAux (A : DiffSpace) :
    (DiffSpace.derived.obj A).Pairing (DiffSpace.derived.obj A) (DiffSpace.derived.obj A) :=
  A.cdga.cup.rg
"""),
            (444, 446, """  (cupPairAux ((Geo.naiveSpaces R).obj X)).H e x y
"""),
            (457, 457, """private lemma isoCupAux {J : Type} [SmallCategory J] {S : LogSch}
    (F : J ⥤ LogFam S) (a : J) (e : i + j = l)
    (x : hcell F (single a) i) (y : hcell F (single a) j) :
    Cx.isoH (cohSingleIso (DR F) a) l (hcup F e x y) =
      (cupPairAux ((spaces F).obj a)).H e
        (Cx.isoH (cohSingleIso (DR F) a) i x) (Cx.isoH (cohSingleIso (DR F) a) j y) :=
  (forms F).hsingle_hcup a e x y
"""),
            (459, 461, """  isoCupAux (Fam (diag X)) point e x y
"""),
        ]),
    'Deep/Relative/ChartModel.lean': (
        '46ff6ed4372280c452203eb53698d6cd64c5210209cba528a86776879254bdcb',
        'f47bec773c9dcb46e26111fe5e29530e4b91afb7003f336174f65289c216f757',
        None, [
            (163, 168, None),
        ]),
    'Deep/Artin/Cross.lean': (
        'a74c3ec32ad415c253b78ddb071d28648e285b3742633277e49b618b1842a07b',
        '1c2208a4b0337e9d66c2a01818eb9fcf3d297d064597037419cda11d188b1da7',
        None, [
            (139, 145, None),
        ]),
    'Deep/Absolute/UnitComparison.lean': (
        '0c95b5aa15ec94fc112c24c6f2c35eed81c13e1abbc32165d462cba7babaae58',
        '1484fa18f76de72a61669c11453165bba977f82226ba0c06673239493fe5674a',
        None, [
            (181, 181, """def symEval {S : LogSch} (F : LogFam S) {y}
    (h : F.total.log.gGlobal y) : (F.evalObj DiffSpace.derived).H 1 :=
  F.diff.symbol h
"""),
            (183, 185, """  symEval B.family hy
"""),
            (194, 195, """      here B 1 ((snOmega p).toTrunc L) (B.family.diff.symbol hy) :="""),
            (208, 208, """private lemma symMapEval {S T : LogSch} {F : LogFam S} {G : LogFam T}
    {u : S ⟶ T} (f : F.Map G u) {y z}
    (h : G.total.log.gGlobal y) (k : F.total.log.gGlobal z)
    (a : f.hom.log.gRawMap y = z) :
    (f.eval DiffSpace.derived).H 1 (symEval G h) = symEval F k :=
  symbol_allows f.allows h k a

private lemma symHEq {S : LogSch} (F : LogFam S) {y}
    (h : F.total.log.gGlobal y) : HEq (symEval F h) (F.diff.symbol h) := HEq.rfl

private lemma applyCast {J : Type*} [Category* J] {P P' Q : Series.{0} J}
    (e : P = P') (f : P'.Map Q) (L : ℕ) (A : Jᵒᵖ) (i : ℤ)
    {x : ((P L).obj A).H i} {x' : ((P' L).obj A).H i}
    (h : HEq x x') (g : P.Map Q)
    (hg : g = Eq.mpr (congrArg (fun F : Series.{0} J => F.Map Q) e) f) :
    ((g L).app A).H i x =
      ((f L).app A).H i x' := by
  subst g
  subst P'
  cases eq_of_heq h
  rfl

private lemma sym_at (h : (dlogInput B).gGlobal y) :
    HEq (show ((LogSeries p L).obj (op B)).H 1 from logClass B h)
      (show (((Ωc p).rg L).obj (op B)).H 1 from B.family.diff.symbol h) :=
  symHEq B.family h

private lemma trunc_def (q : ℕ) [Fact q.Prime] :
    logTruncate q =
      Eq.mpr (congrArg (fun F : Series.{0} (Sn q) => F.Map (ΩSeries q)) (logSeries_eq q))
        (snTruncate q) := rfl

private lemma trunc_sym (h : (dlogInput B).gGlobal y) :
    ((logTruncate p L).app (op B)).H 1 (logClass B h) =
      ((snTruncate p L).app (op B)).H 1 (B.family.diff.symbol h) :=
  applyCast (logSeries_eq p) (snTruncate p) L (op B) 1
    (x := logClass B h) (x' := B.family.diff.symbol h) (sym_at L B h)
    (logTruncate p) (trunc_def p)

private lemma logTruncate_class :
    here B 1 (snBasic p L) ((snChart p).symbol L B y) =
      ((logTruncate p L).app (op B)).H 1 (logClass B hy) :=
  (sn_matches L B hy).trans
    (trunc_sym L B hy).symm

private lemma symInto {S : LogSch} (F : LogFam S) {y}
    (h : F.total.log.gGlobal y) :
    symEval F h = (DiffSpace.into.app F.space).H 1
      ((DiffSpace.sections.obj F.space).cl (F.diff.gDlog₁ h)) := rfl

private lemma symIntoN {K : Type} [Field K] (X : SchFT K) (v : Γ(X.X, ⊤)ˣ) :
    symEval ((LogFam.ofSFT (Sp K)).obj X) (gGlobal_gUnitRaw v) =
      ((Ninto K).app (op X)).H 1 (((NΓ K).obj (op X)).cl (X.dlog v)) :=
  symInto _ _
"""),
            (215, 217, """  exact (symMapEval B.logJ hy (gGlobal_gUnitRaw b) he).trans (symIntoN B.U b)
"""),
            (224, 225, """  exact witness_single B 1 L _ _ _ (logTruncate_class L B hy)"""),
        ]),
    'Deep/Frob/Evaluation.lean': (
        '10a245032752b657732c96d4b21cff3989934edd1610e19d5a1df9df358ac19e',
        'ee8d4ee23ac89bd5f4ff3702ea2d32f18fb2fd4301ad2d266b11311357140ea8',
        None, [
            (314, 314, """private def fromCoeffs {S : LogSch} (E : J ⥤ LogFam S) (A : Cell J) (i : ℤ)
    (x : (coeffs E).hcell A i) : hcell E A i := x

private lemma fromCoeffs_pre {S : LogSch} (E : J ⥤ LogFam S) (K : I ⥤ J) (A : Cell I)
    (x : (coeffs E).hcell (A.map K) i) :
    hpre E K A i (fromCoeffs E _ i x) =
      fromCoeffs (K ⋙ E) A i ((coeffs E).hpre K A i x) := rfl

private lemma fromCoeffs_map {S T : LogSch} {E : J ⥤ LogFam S} {D : J ⥤ LogFam T}
    {z : S ⟶ T} (f : DMap E D z) (x : (coeffs D).hcell A i) :
    f.hcell A i (fromCoeffs D A i x) =
      fromCoeffs E A i (f.coeffArrow.hcell A i x) := rfl
"""),
            (319, 321, """  exact (fromCoeffs_pre F K A (X.allows.cev a.pdb (a.safe_pdb _) _ i x)).trans
    (congrArg (fromCoeffs (K ⋙ F) A i) (X.allows.hpre_cev _ (a.safe_pdb _) K A x))
"""),
            (332, 335, """  symm
  exact (fromCoeffs_map f (Y.allows.cev b.pdb (b.safe_pdb _) A i x)).trans
    (congrArg (fromCoeffs F A i)
      (Y.allows.cev_nat b.pdb (b.safe_pdb _) X.allows a.pdb (a.safe_pdb _)
        u.pdb f.allows s x))
"""),
            (395, 400, """      fromCoeffs F A i (X.allows.cev d (a.safe_pdb _) A i x) := by
  let y := X.allows.cev d (a.safe_pdb _) A i x
  have h := X.allows.cev_nat d (a.safe_pdb _) X.allows a.pdb (a.safe_pdb _)
    (d.map_of_zero a.pdb hf (.id _)) (dmap F).allows dmap_w x
  exact (congrArg (fromCoeffs F A i) h.symm).trans
    ((fromCoeffs_map (dmap F) y).symm.trans
      (DFunLike.congr_fun (DMap.hcell_id (F := F) A i) _))
"""),
            (406, 410, """  exact congrArg (fromCoeffs F A i) (X.allows.cev_fine d (a.safe_pdb _) hf x)

end
"""),
        ]),
    'Deep/Absolute/PPProjective.lean': (
        '7c10e8e9a4ec6074e0f7bb91b0e8135fe8d738f0779e6c3edb1c1e2e57075c49',
        '1fe1d246118e038190c39f783902ddb0739b0e6677ffee38c1457e1f8ff1ed25',
        None, [
            (29, 31, """  snViewAux (ofSFT (Sp (Qpbar p))) Z Y i
"""),
            (60, 60, """private lemma mapLift {I : Type*} [Category* I] (U : J ⥤ I)
    {P Q P' Q' : Iᵒᵖ ⥤ Cx.{0}} {V W : Type*} [Add V] [Add W]
    (e : P = P') (d : Q = Q') (f : Cx.NatX P Q) (g : Cx.NatX P' Q')
    (ef : HEq f g)
    (a : V ≃+ H U Y i P) (a' : V ≃+ H U Y i P')
    (b : W ≃+ H U Y i Q) (b' : W ≃+ H U Y i Q')
    (ea : HEq a a') (eb : HEq b b') (x : V) (y : W)
    (h : b' y = map U Y i g (a' x)) : b y = map U Y i f (a x) := by
  subst P' Q'
  cases eq_of_heq ef
  cases eq_of_heq ea
  cases eq_of_heq eb
  exact h

private lemma aux_heq {I : Type*} [Category* I] {S : LogSch}
    (U : J ⥤ I) (F : I ⥤ LogFam S) :
    HEq (snViewAux F U Y i) (view U Y i (coeffs F)) := HEq.rfl

private lemma dr_heq_aux {I : Type*} [Category* I] {S : LogSch}
    {F G : I ⥤ LogFam S} (f : G ⟶ F) :
    HEq ((DMap.ofHom f).eval DiffSpace.derived) (DMap.ofHom f).coeffArrow.rg :=
  (DMap.ofHom f).of_rg (Int.castRingHom _) (Int.castRingHom _)
    (fun _ _ _ _ m => HEq m (DMap.ofHom f).coeffArrow.rg) HEq.rfl

private lemma viewOverAux {I K : Type*} [Category* I] [Category* K] {S : LogSch}
    (U : J ⥤ I) (T : I ⥤ K) (F : I ⥤ LogFam S) (G : K ⥤ LogFam S)
    (f : T ⋙ G ⟶ F) (x : (coeffs (U ⋙ F)).hcell Y i) :
    snViewAux G (U ⋙ T) Y i
      ((DMap.ofHom (Functor.whiskerLeft U f)).coeffArrow.hcell Y i x) =
      map U Y i ((DMap.ofHom f).eval DiffSpace.derived) (snViewAux F U Y i x) :=
  mapLift Y i U (DR_eq F) (congrArg (fun R => T.op ⋙ R) (DR_eq G))
    ((DMap.ofHom f).eval DiffSpace.derived) (DMap.ofHom f).coeffArrow.rg (dr_heq_aux f)
    (snViewAux F U Y i) (view U Y i (coeffs F))
    (snViewAux G (U ⋙ T) Y i) (view (U ⋙ T) Y i (coeffs G))
    (aux_heq Y i U F) (aux_heq Y i (U ⋙ T) G) x
    ((DMap.ofHom (Functor.whiskerLeft U f)).coeffArrow.hcell Y i x)
    (view_over U Y i T (Q := coeffs G) (DMap.ofHom f).coeffArrow x)
"""),
            (64, 67, """  viewOverAux Y i X (openF p) (snF p) (ofSFT _) (SnPair.logJNat _) x
"""),
        ]),
    'Deep/Frob/Relay.lean': (
        '06ee9409fffe831f4ee0a4420a6fd948ec7811db0b26c5554d4a1c5fcf09cb37',
        '03048d0c90283f19d63a013bad4811548cc90b8c599b8437b8cc1a6bff09acfa',
        None, [
            (229, 229, """private def asCoeffs {T : LogSch} (F : J ⥤ LogFam T) (A : Cell J) (i : ℤ)
    (x : hcell F A i) : (coeffs F).hcell A i := x

private lemma asCoeffs_map {T U : LogSch} {F : J ⥤ LogFam T} {G : J ⥤ LogFam U}
    {z : T ⟶ U} (g : DMap F G z) (y : hcell G A i) :
    asCoeffs F A i (g.hcell A i y) = g.coeffArrow.hcell A i (asCoeffs G A i y) := rfl
"""),
            (234, 234, """  refine Eq.trans ?_ (congrArg ((allows E).baseTray.toTrunc L' |>.hcell A i)
    (asCoeffs_map f x).symm)"""),
        ]),
    'Deep/Frob/RelayEval.lean': (
        '12467cbc7a666591ee98416f6c8167a82ca58215200f7dd646e5323efed2e725',
        'bfd5c7333296ef8907f6c324bfadfbb038afa352da5277533ed2c0cef26d7539',
        None, [
            (400, 400, """def asOpenCoeffs {S : LogSch} (F : J ⥤ LogFam S) (A : Cell J) (i : ℤ)
    (x : LogFam.hcell F A i) : (LogFam.coeffs F).hcell A i := x

private lemma asOpen_pin {I : Type*} [Category* I] {S : LogSch}
    (U : J ⥤ I) (F : I ⥤ LogFam S) (A : Cell J) (i : ℤ)
    (x : ((A.map U).coh (LogFam.DR F)).H i) :
    snViewAux F U A i (asOpenCoeffs (U ⋙ F) A i (LogFam.hpre F U A i x)) =
      Piece.pin U A i (LogFam.DR F) x := rfl
"""),
            (402, 406, """    (A.map X).fromN i x = openClass X A i (asOpenCoeffs (Fam X) A i (A.mapN X i x)) := by
  have h : openView X A i (asOpenCoeffs (Fam X) A i (A.mapN X i x)) = Piece.pin X A i (Geo.N (Qpbar p)) x :=
    asOpen_pin X (LogFam.ofSFT (Sp (Qpbar p))) A i x
  exact ((openClass_apply X A i (asOpenCoeffs (Fam X) A i (A.mapN X i x))).trans"""),
            (426, 427, """    (overModel α c).Agrees (permits_units X) L (asOpenCoeffs (Fam X) A i (pullH c A i x)) a :="""),
        ]),
    'Deep/Relative/Reflect.lean': (
        '4bfb0d0223f51b3be8d672d2f21043976f2f4911991ebbcd150afeff37a7037c',
        '844806b00c4e32e6e0edccffa33c7076346f7476398aea1a99a31ab6853da3e6',
        None, [
            (35, 35, """def asOpenCoeffs {S : LogSch} (F : J ⥤ LogFam S) (A : Cell J) (i : ℤ)
    (x : LogFam.hcell F A i) : (LogFam.coeffs F).hcell A i := x

private lemma asOpen_pin {I : Type*} [Category* I] {S : LogSch}
    (U : J ⥤ I) (F : I ⥤ LogFam S) (A : Cell J) (i : ℤ)
    (x : ((A.map U).coh (LogFam.DR F)).H i) :
    snViewAux F U A i (asOpenCoeffs (U ⋙ F) A i (LogFam.hpre F U A i x)) =
      Piece.pin U A i (LogFam.DR F) x := rfl
"""),
            (37, 41, """    openClass Z Y i (asOpenCoeffs (fam Z) Y i (Y.mapN Z i x)) = (Y.map Z).fromN i x := by
  have h : openView Z Y i (asOpenCoeffs (fam Z) Y i (Y.mapN Z i x)) = Piece.pin Z Y i (Geo.N (Qpbar p)) x :=
    asOpen_pin Z (LogFam.ofSFT (Sp (Qpbar p))) Y i x
  exact (openClass_apply Z Y i (asOpenCoeffs (fam Z) Y i (Y.mapN Z i x))).trans"""),
            (53, 53, """private lemma wrapped_asCoeff {S : LogSch} {F : J ⥤ LogFam S} {B : Type} [CommRing B]
    {s : S.X ⟶ Sp B} {φ : A →+* B} {j : spaceOf F ⟶ plain M}
    (u : SchemeU.Over M F s φ j) {m : ℕ} (r : Ready F m) (Y : Cell J) (i : ℤ)
    (y : (SchemeU.u M m).hcell Y i) :
    asOpenCoeffs F Y i (ChartModel.wrapped u r Y i y) = (u.pullD r).hcell Y i y :=
  ChartModel.wrapped_apply u r Y i y
"""),
            (55, 56, """    (overModel h e).Agrees (permits_units Z) m (asOpenCoeffs (fam Z) Y i (ChartModel.wrapped h r Y i y)) y := by"""),
            (57, 58, """  change Matches (permits_units Z) (asOpenCoeffs (fam Z) Y i (ChartModel.wrapped h r Y i y))"""),
            (59, 60, """  erw [wrapped_asCoeff, Over.pullD, CDGACoeffs.Map.hcell_post]"""),
            (71, 72, """  have ht : Ticket pp m hl (openClass Z Y i (asOpenCoeffs (fam Z) Y i (ChartModel.wrapped h r Y i y))) y :="""),
            (73, 74, """  have he := (openClass_mapN Y i x).symm.trans (congrArg (openClass Z Y i) (congrArg (asOpenCoeffs (fam Z) Y i) hx))"""),
            (152, 152, """private lemma baseChange_diagram {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (f : A ≃ₗ[R] B) (x : T ⊗[R] A) :
    (f.baseChange R T A B) x = f.toLinearMap.baseChange T x := rfl

private lemma period_generic (l : Lens S p d) (m n : ℕ) (t : l.tensors m) :
    l.period m n t =
      PM.period p (Lens.cut m) n l.base S.markCell S.r
        ((S.markCell.mapETZX l.fiber (SFT.forget _) p S.r).toLinearMap.baseChange (l.coeff m ⊤) t) :=
  (l.period_apply m n t).trans
    (congrArg (PM.period p (Lens.cut m) n l.base S.markCell S.r)
      (baseChange_diagram (T := l.coeff m ⊤) l.diagramEt t))

private lemma toPiece_apply {J : Type} [SmallCategory J] (Y : Cell J) (i : ℤ)
    (Z : J ⥤ SchFT (Qpbar p)) (m : ℕ)
    (t : PP.PC p m ⊗[ℤ_[p]] (Y.map Z).ETZ p i) :
    (Y.mapETZX Z (SFT.forget _) p i).toLinearMap.baseChange (PP.PC p m) t =
      toPiece Y i Z m t := rfl

private lemma period_at_lens (q : ClosedPt S p) (g : K.Arrow q.pt) (m n : ℕ)
    (t : (q.lens g d).tensors m) :
    (q.lens g d).period m n t =
      PM.period p (.fine m) n ((baseO p).reindex q.fiber) S.markCell S.r
        (toPiece S.markCell S.r q.fiber m t) :=
  (period_generic (q.lens g d) m n t).trans
    (congrArg (PM.period p (.fine m) n ((baseO p).reindex q.fiber) S.markCell S.r)
      (toPiece_apply S.markCell S.r q.fiber m t))

private lemma reflect_eval (q : ClosedPt S p) (g : K.Arrow q.pt)
    (m n : ℕ) (y : D.H m) :
    (q.lens g d).eval D m n y =
      ((q.overCenter D g).eval (Lens.cut m) n).hcell S.markCell S.r y := by
  rw [q.evaluate D g]
  rfl
"""),
            (157, 159, """  refine Eq.trans ?_ e.symm
  apply congrArg (PP.pay (X := S.atPt q.x) (i := S.r) m)"""),
            (161, 166, """  exact (basin_period D m (q.planet g) (belt_sub d (q.mem g)) n y).trans
    ((reflect_eval D q g m n y).trans
      ((a n).symm.trans (period_at_lens (d := d) q g m n t).symm))
"""),
        ]),
    'Deep/TraySh/SchemeUProof.lean': (
        'e0d9efd0dc857d25c9fc556e9b317ebc2cc817ceefb0b6209198a139e28a26df',
        '3bf6f536b82ae88c058e6fe359d60b1a45a03fccfb9fdc8affb6b1ca354dc0c7',
        None, [
            (296, 300, """private lemma factsFinite
    [Tray.U.GrFinite.{0, 0, 0}] [Tray.U.GrLocality.{0, 0, 0, 0, 0}] [QC.CohFinite.{0}]
    {A : Type} [CommRing A] [IsNoetherianRing A]
    {J : Type} [SmallCategory J] (M : J ⥤ SchFT A) (hp : ∀ i, IsProjective (M.obj i).π)
    (m : ℕ) (W : Cell J) (n : ℤ) : Module.Finite A ((u M m).hcell W n) := by"""),
            (303, 304, """
private lemma factsBC
    [Tray.U.GrFinite.{0, 0, 0}] [Tray.U.GrLocality.{0, 0, 0, 0, 0}] [QC.CohFinite.{0}]
    {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A]
    {σ : A →+* B} (S : Submonoid A) (hl : letI := σ.toAlgebra; IsLocalization S B)
    {J : Type} [SmallCategory J] {M : J ⥤ SchFT A} {N : J ⥤ SchFT B}
    (a : SFT.CartNat (Sp.map σ) N M) (m : ℕ) (W : Cell J) (n : ℤ) :
    IsBC σ ((pull a m).hcell W n) := by"""),
            (314, 314, """public theorem Facts.assemblyStep
    [Tray.U.GrFinite.{0, 0, 0}] [Tray.U.GrLocality.{0, 0, 0, 0, 0}] [QC.CohFinite.{0}] :
    Facts where
  finite M hp m W n := factsFinite M hp m W n
  baseChange {A B} _ _ _ {σ} S hl {J} _ {M N} a m W n := factsBC (σ := σ) S hl a m W n
"""),
        ]),
    'Geo/Deligne/MixedLog.lean': (
        '45eb4e7f0f71b19118a0cf44728a674f3207ce91c8b2606640c9b34a62079a31',
        '64d4f22a620e37e57f570593d6a17641d8bc7739422d219dde97297345d30867',
        None, [
            (126, 126, """private theorem outcome_congr {J : Type*} [Category* J] {I : Integrator J}
    {L H L' H' B : J ⥤ Cx} {F F' : ℤ → J ⥤ Cx}
    {log : Cx.NatX L H} {log' : Cx.NatX L' H'}
    {inc : ∀ p, Cx.NatX (F p) L} {inc' : ∀ p, Cx.NatX (F' p) L'}
    {co : Cx.NatX B H} {co' : Cx.NatX B H'} {c : Cx.NatX B B} {t : FilTest B}
    (hl : L = L') (hh : H = H') (hf : ∀ p, F p = F' p)
    (e : HEq log log') (d : ∀ p, HEq (inc p) (inc' p)) (a : HEq co co')
    (h : Outcome I log inc co c t) : Outcome I log' inc' co' c t := by
  cases hl
  cases hh
  cases funext hf
  rw [← eq_of_heq e, ← funext (fun p => eq_of_heq (d p)), ← eq_of_heq a]
  exact h

private theorem pre_inc {A J : Type*} [Category* A] [Category* J] {S : Sites A}
    (D : Coeffs S) (Y : J ⥤ A) (p : ℤ) :
    HEq ((D.pre Y).cut p).ι.rg (((D.cut p).ι.pre Y).rg) := by
  suffices ∀ {P Q R : Coeffs (S.pre Y)} (u : P.Hom R) (v : Q.Hom R),
      P = Q → HEq u v → HEq u.rg v.rg by exact this _ _ rfl HEq.rfl
  intro P Q R u v hp he
  cases hp
  cases he
  rfl

private theorem pre_cx {A J : Type*} [Category* A] [Category* J] {S : Sites A}
    (D : Coeffs S) (Y : J ⥤ A) (p : ℤ) :
    ((D.pre Y).cut p).cx.Rsections = ((D.cut p).cx.pre Y).Rsections :=
  congrArg Coeffs.Rsections (show ((D.pre Y).cut p).cx = (D.cut p).cx.pre Y from rfl)

private theorem whisker_twice {A J X : Type*} [Category* A] [Category* J] [Category* X]
    {P Q : Xᵒᵖ ⥤ Cx} (f : Cx.NatX P Q) (G : J ⥤ A) (U : A ⥤ X) :
    HEq (f.whisker (G ⋙ U).op) ((f.whisker U.op).whisker G.op) := HEq.rfl

private theorem nat_rg {J : Type*} [Category* J] (D : DiffSpace.SheafTheory)
    {X Y : J ⥤ DiffSpace} (η : X ⟶ Y) : HEq (D.nat η).rg (D.hyper.nat η) := HEq.rfl

private theorem nat_reindex {A J : Type*} [Category* A] [Category* J] (P : DiffSpace.Theory)
    {X : A ⥤ DiffSpace} {Y : J ⥤ DiffSpace} {G : J ⥤ A} (η : G ⋙ X ⟶ Y) :
    HEq (P.nat η) (show Cx.NatX (P.eval Y) (G.op ⋙ P.eval X) from P.nat η) := HEq.rfl

private theorem hom_rg {J : Type*} [Category* J] {D E : DiffSpace.SheafTheory}
    (u : D.Hom E) (Y : J ⥤ DiffSpace) : HEq (u.hom.pre Y).rg (u.hyper.eval Y) := HEq.rfl
"""),
            (127, 128, """    (D : DiffSpace.SheafTheory) {X : A ⥤ DiffSpace} {Y : J ⥤ DiffSpace} {G : J ⥤ A}"""),
            (129, 137, """    {co : Cx.NatX B (D.coeffs (G ⋙ X)).Rsections}
    {co' : Cx.NatX B (G.op ⋙ D.hyper.eval X)} {c : Cx.NatX B B} {t : FilTest B}
    (a : HEq co co')
    (h : Outcome I (D.nat η).rg (fun p => ((D.coeffs Y).cut p).ι.rg) co c t) :
    Outcome I (show Cx.NatX (D.hyper.eval Y) (G.op ⋙ D.hyper.eval X) from D.hyper.nat η)
      (fun p => (D.cut p).ι.hyper.eval Y) co' c t :=
  outcome_congr (D.hyper_eval Y).symm
    ((D.hyper_eval (G ⋙ X)).symm.trans (D.hyper.eval_reindex _ _))
    (fun p => (pre_cx D.data Y p).trans ((D.cut p).sh.hyper_eval _).symm)
    ((nat_rg D η).trans (nat_reindex D.hyper η))
    (fun p => (pre_inc D.data Y p).trans (hom_rg (D.cut p).ι Y)) a h
"""),
            (164, 166, """private lemma hol_rg : PlotCat.holConst.single.rg = PlotCat.holAugment :=
  PlotCat.holScalars.augment_eq.symm
"""),
            (167, 167, """private lemma co_rg : HEq (co s).rg (restrictMap (toHol s)) :=
  (heq_of_eq (PlotCat.holConst.single.rg_pre (onOpen s))).trans
    ((heq_of_eq (congrArg (fun x => Cx.NatX.whisker x (onOpen s).op) hol_rg)).trans
      (whisker_twice PlotCat.holAugment (SnPair.openF _) (SFT.anPlotFunctor (Sp.pt s))))

omit [LogPurity] in"""),
            (177, 178, """  rw [← c_rg, ← weight_test]"""),
            (179, 182, """    (Y := logHolSpaces s) (spacesOpenHol s) (co_rg s) (raw s I)
"""),
        ]),
    'Geo/Katz/Fiber.lean': (
        '758de5dd6eb60984e4102713b5716e12f95ed27ae6fd896020b426b901c65249',
        '4e67cd938fe2f23e980e244203d1f51171d773bfaff812c091c3c0407459cf7d',
        None, [
            (75, 75, """open DiffSpace

private lemma transportH {P Q R U : Jᵒᵖ ⥤ Cx}
    {u : Cx.NatX P Q} {v : Cx.NatX R U} {x : (W.coh P).H i} {y : (W.coh R).H i}
    (e : P = R) (g : Q = U) (f : HEq u v) (h : HEq x y) :
    HEq ((W.cohNat u).H i x) ((W.cohNat v).H i y) := by
  cases e
  cases g
  cases f
  cases h
  rfl

private lemma fc_eq : (fc κ Y).cx.Rsections = Y.op ⋙ Hol κ :=
  (congrArg Coeffs.Rsections
    (show (fc κ Y).cx = deRham.coeffs (Y ⋙ holSpaces κ) from rfl)).trans
    ((deRham.hyper_eval (Y ⋙ holSpaces κ)).symm.trans (derived.eval_reindex _ _))

private lemma hyper_nat_heq (D : DiffSpace.SheafTheory) {P Q : J ⥤ DiffSpace}
    (η : P ⟶ Q) : HEq (D.nat η).rg (D.hyper.nat η) := HEq.rfl

private lemma reindex_heq {A : Type*} [Category* A] (D : DiffSpace.Theory)
    {P Q : A ⥤ DiffSpace} (η : P ⟶ Q) (F : J ⥤ A) :
    HEq (D.nat (Functor.whiskerLeft F η)) ((D.nat η).whisker F.op) := HEq.rfl

private lemma nat_map {A : Type*} [Category* A] (D : DiffSpace.SheafTheory)
    {P Q : A ⥤ DiffSpace} (η : P ⟶ Q) (F : J ⥤ A) :
    HEq (D.nat (Functor.whiskerLeft F η)).rg ((D.hyper.nat η).whisker F.op) :=
  (hyper_nat_heq D (Functor.whiskerLeft F η)).trans (reindex_heq D.hyper η F)

private lemma scalar_heq {P : J ⥤ DiffSpace} (b : DiffSpace.Scalars P ℂ) :
    HEq b.over.constMap.single.rg b.augment := HEq.rfl

private lemma augment_heq {A : Type*} [Category* A] {P : A ⥤ DiffSpace}
    (b : DiffSpace.Scalars P ℂ) (F : J ⥤ A) :
    HEq (b.reindex F).augment (b.augment.whisker F.op) := HEq.rfl

private lemma single_map {A : Type*} [Category* A] {P : A ⥤ DiffSpace}
    (b : DiffSpace.Scalars P ℂ) (F : J ⥤ A) :
    HEq (b.reindex F).over.constMap.single.rg (b.augment.whisker F.op) :=
  (scalar_heq (b.reindex F)).trans (augment_heq b F)

private lemma arrow_eq :
    HEq (arrow κ Y).cx.rg ((NtoHol κ).whisker Y.op) :=
  nat_map deRham (compareSpaces κ) Y

private lemma single_eq :
    HEq (c κ Y).single.rg ((toHol κ).whisker Y.op) :=
  (single_map (holScalars κ) Y).trans
    (heq_of_eq (congrArg (fun u => Cx.NatX.whisker u Y.op) (toHol_eq κ).symm))

private lemma hcoeff_heq {S : LogSch} (G : J ⥤ LogFam S) {R : Type} [CommRing R]
    (α : R →+* S.X.𝒪.Sections) (x : hcell G W i) :
    HEq (hcoeff G α W i x) x := HEq.rfl

private lemma bridgeX (x : hcell (alg Y) W i) :
    HEq (compare κ Y W i x) ((W.cohNat ((NtoHol κ).whisker Y.op)).H i x) :=
  transportH W i (u := (arrow κ Y).cx.rg) (v := (NtoHol κ).whisker Y.op)
    (x := hcoeff (alg Y) (LogSch.spScalars K) W i x) (y := x)
    ((deRham.hyper_eval (spaces (alg Y))).symm.trans (DR_pre _ _))
    (fc_eq κ Y) (arrow_eq κ Y) (hcoeff_heq W i (alg Y) (LogSch.spScalars K) x)

private lemma bridgeZ (z : W.HSh (an κ Y) ℂ i) :
    HEq (betti κ Y W i z) ((W.cohNat ((toHol κ).whisker Y.op)).H i z) :=
  (heq_of_eq (DFunLike.congr_fun (Coeffs.Hom.hcell_arrow (c κ Y).single W i) z)).trans
    (transportH W i (u := (c κ Y).single.rg) (v := (toHol κ).whisker Y.op)
      (x := z) (y := z) rfl (fc_eq κ Y) (single_eq κ Y) HEq.rfl)
"""),
            (80, 85, """  exact eq_of_heq ((bridgeX κ Y W i x).symm.trans ((heq_of_eq h).trans (bridgeZ κ Y W i z)))
"""),
        ]),
    'MumfordTate/M/MarkMarkerSpread.lean': (
        '87daca3daf5e169a7ba87918268451ee6800cf544a681b9e69bb18623635e507',
        '29fc64a98bdde2eb00c1ec8cc15f776b2fbac5a073d0002f58a0acc008c61761',
        None, [
            (96, 96, """private lemma spread_aff (N : ℤ) (hN : N ≠ 0) [IsLocalization.Away N R]
    (a : C'.Cart f C) [Finite I] (e : Module.Basis I ℚ[X] (C'.chartH C'.aff W i)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (g : R →+* ℤ_[p.val])
      (D : NcfLine J ι ℤ_[p.val]) (b : D.Cart g C)
      (u : R →+* ℚ_[p.val]) (E : NcfLine J ι ℚ_[p.val]) (c : E.Cart u C)
      (va : (algebraMap ℚ ℚ_[p.val]).comp f = u)
      (ub : (algebraMap ℤ_[p.val] ℚ_[p.val]).comp g = u),
      D.UniformChart D.aff W ∧
        ∃ e' : Module.Basis I ℤ_[p.val][X] (D.chartH D.aff W i),
        ∀ j, (c.factor b _ ub).chartPull (c.factor b _ ub).aff W i (e' j) =
          (c.factor a _ va).chartPull (c.factor a _ va).aff W i (e j) := by
  filter_upwards [spread_chart N hN a a.aff e] with p h g D b u E c va ub
  obtain ⟨ua, e', he⟩ := h g D b D.aff b.aff
  exact ⟨ua, e', fun j => agrees a b c va ub (he j)⟩
"""),
            (126, 127, """  filter_upwards [spread_aff N hN a e, spread_chart N hN a a.inv k,"""),
            (131, 132, None),
            (137, 137, """  obtain ⟨ua,e',he⟩ := h₁ g D b u _ c rfl ub"""),
            (138, 139, """    (c.factor a _ rfl) (c.factor b _ ub) ?_ he"""),
        ]),
}

def rewrite(data,before,after):
    if before is not None:
        return data.replace(before.encode(),after.encode(),1)
    # Python slices of the original LF source, applied from the end.
    lines=data.decode().split('\n')
    for i,j,text in reversed(after):
        lines[i:j]=[] if text is None else text.split('\n')
    return '\n'.join(lines).encode()
