import FenceTrap261
import PoleConnection261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Chambers.Single (X Y west east cY)
variable {r : Data} {z : ℝ → Space}

def mirror (u : Space) : Space := (-u.1,u.2)
theorem mirror_cont : Continuous mirror := by unfold mirror; fun_prop
theorem turn_back (u : Space) : mirror (mirror u) = u := by simp [mirror]

namespace Data

def dual (r : Data) : Data :=
  ⟨{r.p with d := -r.p.d,e := -r.p.e},r.b,-r.l,r.c⟩

theorem Ready.reverse (h : r.Ready) : r.dual.Ready := by
  refine ⟨h.lo,h.hi,h.offset,h.cpos,h.drift,?_,?_,?_⟩
  · dsimp [dual]
    linarith only [h.tune]
  · intro y w hy
    have ht : r.dual.form y w = r.form y (-w) := by unfold form A B C D dual; dsimp only; ring
    rw [ht]
    exact h.quad _ _ hy
  intro x y hy hx
  simpa [ang,hom,Offset.Raw.make,dual] using h.pole x y hy hx

theorem Ready.view (h : r.Ready) : View r 0 r.p.make := by
  refine ⟨h,?_⟩
  simpa [change_id] using change_spec Id2 0 r.p.make id_pos.ne'

theorem mirror_rate (r : Data) (u : Space) :
    compact r.dual.p.make (mirror u) = -mirror (compact r.p.make u) := by
  have he : hom r.dual.p.make (-u.1) u.2 = hom r.p.make u.1 u.2 := by
    ext <;> simp [dual,hom,Offset.Raw.make]
  unfold compact radial mirror
  dsimp only
  rw [he]
  ext <;> simp <;> ring

theorem motion (hz : Trajectory r.p.make z) :
    Trajectory r.dual.p.make (fun t => mirror (z (-t))) := by
  constructor
  · intro t
    simpa [mirror,disk] using hz.mem (-t)
  · intro t
    have hx := (hz.X (-t)).comp t (hasDerivAt_neg t)
    have hy := (hz.Y (-t)).comp t (hasDerivAt_neg t)
    have hw := (hz.W (-t)).comp t (hasDerivAt_neg t)
    apply ((hx.neg.prodMk hy.neg).prodMk hw).congr_deriv
    rw [mirror_rate]
    ext <;> simp [mirror]
  intro t he
  rw [mirror_rate,neg_eq_zero] at he
  exact hz.moving (-t) (by rw [←turn_back (compact _ _),he]; simp [mirror])

end Data
end Chambers.Fence
