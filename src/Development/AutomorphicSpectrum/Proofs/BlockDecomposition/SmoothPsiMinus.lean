module

public import Mathlib
public import Development.WeilBound.CoreStatements.TemperedRepresentationTheory.MirabolicDerivatives.TwistedKernels.ExPhiPlusOnto

@[expose] public section

open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun

namespace GlobalTheory.CompanionTheory.BZMirFun

open Matrix

variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem continuous_glEmbHom (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) : Continuous (glEmbHom k n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  show Continuous fun A : Matrix (Fin n) (Fin n) k => glEmbMat k n A i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases <;> simpa [glEmbMat] using continuous_const
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa [glEmbMat] using continuous_const
    | cast j =>
      simp only [glEmbMat, Fin.lastCases_castSucc]
      exact (continuous_apply j).comp (continuous_apply i)

theorem continuous_levi (n : ℕ) : Continuous (levi k n) := by
  have h : Continuous (glEmb k n) := Continuous.units_map _ (continuous_glEmbHom k n)
  exact h.subtype_mk _

theorem smPsiMinus : SmPsiMinus k := by
  intro n V _ _ τ hτ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let _ : MulAction (GL (Fin n) k) (TwJacquet τ (MirUin k n) 1) := MulAction.compHom _ (psiMinus k τ)
  exact (MulAction.stabilizer (GL (Fin n) k)
    (Submodule.Quotient.mk v : TwJacquet τ (MirUin k n) 1)).isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (((hτ v).preimage (continuous_levi k n)).mem_nhds (by simp))
      fun g (hg : τ (levi k n g) v = v) => congrArg Submodule.Quotient.mk hg)

end GlobalTheory.CompanionTheory.BZMirFun
