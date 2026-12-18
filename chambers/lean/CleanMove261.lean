import ForceMove261
import TestChange261

/-! Pointwise exclusion of neutral transverse returns. -/
open Set
noncomputable section
namespace Chambers.Tests
open FourCycles (Field Conjugacy Surrounds ReturnAt)
open Chambers.Affine
variable {F H : Field} {f g : Coeff} {m : Plane} {M : Matrix2} {u : Plane} {r : ℝ}

def Clean (F : Field) (m : Plane) :=
  ∀ G, Surrounds G m → ∀ P x, ReturnAt F G P x → deriv P x ≠ 1

theorem Clean.pull (b : Conjugacy F H) (hs : ContDiff ℝ 3 b.map)
    (h : Clean H (b.map m)) : Clean F m := by
  intro G hG P x hP hd
  obtain ⟨Q,hQ,he⟩ := b.returnAt hP hs
  apply h _ (Conjugacy.surrounds_map b.map hG) _ _ hQ
  rcases he with ⟨_,rfl⟩ | ⟨_,he⟩
  · exact hd
  simpa [hd] using he

theorem Clean.unpush (b : Pushes M u f g) (h : Clean (field g) (act M m+u)) :
    Clean (field f) m := by
  have hs : ContDiff ℝ 3 b.conjugacy.map := by
    change ContDiff ℝ 3 (fun p => act M p + u)
    unfold act;fun_prop
  exact Clean.pull b.conjugacy hs h

theorem Clean.unscale (hr : r≠0) (h : Clean (field (r • f)) m) : Clean (field f) m :=
  Clean.pull (clockChange f r hr) contDiff_id h

theorem Clean.no_neutral (h : Clean (field f) m)
    (hs : ∀ G, (field f).PeriodicOrbit G → Surrounds G m) : ¬neutral f := by
  intro hn
  obtain ⟨G,P,r,hP,hd⟩ := (Return.neutral_iff_return _).mp hn
  exact h G (hs _ hP.1) P r hP hd

end Chambers.Tests
