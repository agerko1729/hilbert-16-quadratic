import SingleSpin261
import BoundaryRepulsion261

/-! A polynomial barrier excludes the outgoing horizontal
saddle from the forward closure of an upper orbit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Single
open Chambers.Affine Chart Wheel
variable {f g : Coeff} {p : Plane} {u : Space} {z : ℝ → Space}

def east : Space := ((1,0),0)
def west : Space := ((-1,0),0)
def X (p : Plane) (u : Space) := u.1.1+p.1*u.2
def Y (p : Plane) (u : Space) := u.1.2+p.2*u.2
def H (g : Coeff) (p : Plane) (u : Space) :=
  (X p u-radial g u)*u.1.1-(compact g u).1.1
def K (f g : Coeff) (u : Space) :=
  (f 6-2*(f 6/4)*radial g u)*u.1.1-(f 6/4)*(compact g u).1.1
def L (f : Coeff) (p : Plane) (u : Space) := Y p u+(f 6/4)*u.2^2

theorem cY (p : Plane) : Continuous (Y p) := by unfold Y; fun_prop
theorem cL (f : Coeff) (p : Plane) : Continuous (L f p) := by unfold L Y; fun_prop

namespace Center
variable (h : Center f g p)
include h

theorem transverse (u : Space) : (hom g u.1 u.2).2 = X p u*Y p u+f 6*u.2^2 := by
  have he := h.push.action (u.1+u.2 • p,u.2)
  simp only [ext_apply,pairH,act_id,smul_neg,add_neg_cancel_right] at he
  rw [he]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.model.rect
  simp [X,Y,hom,h₁,h₂,h₃,h₄,h₅]; ring

theorem rate (hz : Trajectory g z) (t : ℝ) :
    HasDerivAt (Y p ∘ z) ((X p (z t)-radial g (z t))*Y p (z t)+f 6*(z t).2^2) t := by
  have he := (hz.Y t).add ((hz.W t).const_mul p.2)
  refine he.congr_deriv ?_
  change (hom g (z t).1 (z t).2).2-radial g (z t)*(z t).1.2 + p.2*(-radial g (z t)*(z t).2) = _
  rw [h.transverse]
  unfold Y
  ring

theorem upper (hz : Trajectory g z) (hw : 0 < (z 0).2) (hy : 0 < Y p (z 0)) (t : ℝ) (ht : 0 ≤ t) :
    0 < Y p (z t) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hy
  apply FourCycles.Excursion.upcross (f:=Y p ∘ z) ht (fun u _ => (h.rate hz u).differentiableAt) _ hy.le
  intro s _ he
  change Y p (z s) = 0 at he
  rw [(h.rate hz s).deriv,he,mul_zero,zero_add]
  exact mul_pos h.model.a (sq_pos_of_pos (hz.height_pos hw _))

theorem margin : ∃ d > (0:ℝ), ∀ u ∈ disk, 0 ≤ u.1.1 → 0 ≤ Y p u → L f p u ≤ d →
    0 < H g p u ∧ 0 < K f g u := by
  let S := disk ∩ {u | 0 ≤ u.1.1} ∩ {u | 0 ≤ Y p u} ∩ ({u | H g p u ≤ 0} ∪ {u | K f g u ≤ 0})
  have hH : Continuous (H g p) := by unfold H X compact radial hom; fun_prop
  have hK : Continuous (K f g) := by unfold K compact radial hom; fun_prop
  have hc : IsCompact S := ((disk_compact.inter_right (isClosed_le continuous_const
    (continuous_fst.comp continuous_fst))).inter_right (isClosed_le continuous_const
    (cY _))).inter_right ((isClosed_le hH continuous_const).union (isClosed_le hK continuous_const))
  have hp : ∀ u ∈ S, 0 < L f p u := by
    intro u hu
    obtain ⟨⟨⟨hd,hx⟩,hy⟩,hr⟩ := hu
    change 0 ≤ Y p u at hy
    change 0 ≤ u.1.1 at hx
    have ha := h.model.a
    by_contra! he
    unfold L at he
    have hw : u.2 = 0 := by
      by_contra hn; nlinarith only [mul_pos ha (sq_pos_of_ne_zero hn),hy,he]
    unfold Y at he hy
    rw [hw] at he hy
    have hz : u.1.2 = 0 := by linarith only [hy,he]
    have heq : u.1.1 = 1 := by
      have hh := hd.1
      rw [hw,hz] at hh
      nlinarith only [hh,hx]
    have he' : u = east := Prod.ext (Prod.ext heq hz) hw
    subst u
    have hn : g 3 = f 3 := by simpa [hom] using congrArg Prod.fst (h.high (1,0))
    rcases hr with hr|hr
    · change H g p east ≤ 0 at hr
      simp [H,X,east,compact,radial,hom,hn] at hr
      linarith only [hr,h.model.k']
    change K f g east ≤ 0 at hr
    simp [K,east,compact,radial,hom,hn] at hr
    nlinarith only [hr,ha,mul_pos ha (sub_pos.mpr h.model.k')]
  obtain ⟨d,hd,he⟩ := Repulsion.floor hc (cL _ _) hp
  refine ⟨d,hd,fun u hu hx hy ht => ⟨lt_of_not_ge ?_,lt_of_not_ge ?_⟩⟩
  · exact fun hh => ht.not_gt (he _ ⟨⟨⟨hu,hx⟩,hy⟩,.inl hh⟩)
  exact fun hh => ht.not_gt (he _ ⟨⟨⟨hu,hx⟩,hy⟩,.inr hh⟩)

end Center
end Chambers.Single
