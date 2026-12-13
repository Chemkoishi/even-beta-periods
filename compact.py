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
}
