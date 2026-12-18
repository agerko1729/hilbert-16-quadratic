import AscendStraight261
import AscendTerminal261
import AscendPulse261
import Successive261

/-! The trace wall as a polynomial graph in the affine slice. Its
positive side gives a source whenever the upper nest is nonempty. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Motion
open Confinement (horiz)
open Bautin (model)
variable {p : Params} {m : Plane} {x L R : ℝ}

def ceiling (p : Params) (A e : ℝ) := (1+p.q)*p.t^2-A*(p.C*A+e)
def height (p : Params) (u : Base) := u.2.2-ceiling p u.1 u.2.1
def margin (p : Params) (u : Point) := height p u.2

theorem height_eq (h : p.saddleRange) : p.R p.A=height p (base p) := by
  have hv : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.1.ne']
  rw [Params.R,hv,height,base,ceiling]
  linear_combination p.t*(id_t h)

theorem margin_reg (p : Params) : ContDiff ℝ ω (margin p) := by
  unfold margin height ceiling
  fun_prop

theorem margin_deriv (p : Params) (u : Point) :
    col (margin p) bias u=1 ∧ col (margin p) rad u=0 := by
  have hd : DifferentiableAt ℝ (margin p) u := (margin_reg p).contDiffAt.analyticAt.differentiableAt
  rw [←glide_D _ hd,←glide_D _ hd]
  have hb : (fun t => margin p (glide bias (u,t)))=(fun t => margin p u+t) := by
    funext t
    simp [margin,height,bias,glide]
    ring
  have hr : (fun t => margin p (glide rad (u,t)))=(fun _ => margin p u) := by
    funext t
    simp [margin,height,rad,glide]
  rw [hb,hr]
  exact ⟨((hasDerivAt_id' (0:ℝ)).const_add _).deriv,deriv_const _ _⟩

theorem alpha_neg (h : OneSide p) : p.α<0 ↔ 0<height p (base p) := by
  rw [Params.α,height_eq h.hp,div_lt_iff₀ (add_pos zero_lt_one h.pos),zero_mul,neg_lt_zero]

theorem positive_pulse (h : OneSide p) (he : p.field.eval m=0) (hy : 0<m.2)
    (hm : 0<height p (base p)) (hx : x∈Ioo L R)
    (hr : ∀ r∈Icc L R, Confinement.HasRay p.field m r)
    (h₁ : Confinement.delta p.field m L<0) (h₂ : 0<Confinement.delta p.field m x)
    (h₃ : Confinement.delta p.field m R<0) : Nonempty (Stack p m) := by
  have ha := (alpha_neg h).mpr hm
  have ht : p.field.trace m≠0 := fun hh => ha.ne (vertex_eq h he hy hh).2
  apply pulse he hy _ hx hr h₁ h₂ h₃
  obtain ⟨u,hu,hu',_⟩ := find_cross true (f:=Confinement.delta p.field m) hx.1
    (fun r h => ((hr r ⟨h.1,h.2.trans hx.2.le⟩).regular he).1.sub analyticAt_id) ⟨h₁.le,h₂.le⟩
  have H : Cross p m u := ⟨he,hy,hr _ ⟨hu.1,hu.2.trans hx.2.le⟩,sub_eq_zero.mp hu'⟩
  have hn := strong_orbit H.periodic he (horiz p) ht H.surrounds
  rcases Params.sign_of_upper_mark h.hp hy ⟨_,hn⟩ with hu|hu|hu
  · exact (ha.not_ge hu.2.le).elim
  · exact (ht hu.1).elim
  exact hu.1

theorem negative_test (hz : vel (model p) m=0) (ht : tr (model p) m=0) (hd : 0<det (model p) m)
    (hn : Hopf.first (model p) m<0) (hu : 0<x) :
    ∃ L∈Ioo 0 x, Confinement.delta p.field m L<0 := by
  have h := Hopf.zeroTrace ht hd
  let a := Focus.General.mode (field (model p)) m
  have hs : Focus.General.D4 a<0 := by change 8*Focus.General.D4 a<0 at hn; linarith
  let P := Focus.General.order h (Focus.General.F4 a) hs.ne
  have hc : P.c<0 := by
    have hw := h.wpos
    exact mul_neg_of_pos_of_neg (by positivity) hs
  obtain ⟨r,hr,hh⟩ := Hopf.stable_test P h (mul_pos_of_neg_of_neg hc (show (-1:ℝ)<0 by norm_num)) hu
  have hi := hh.self_of_nhds hz
  refine ⟨r,hr,?_⟩
  simpa [Hopf.displacement,model_field] using hi

end Chambers.Ascend
