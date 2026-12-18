import BautinWide261
import BautinTravelSlope261

/-! Physical conversion between the rising flight and the
four-coordinate opposite profile. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Wide
open Sky
open FourCycles (Params)
variable {q c b : ℝ} (h : Wide q c)

def move (q b f : ℝ) := (q+(1-b)*f)/((1-q)*(1+2*q))
def read (q b s : ℝ) := ((1-q)*(1+2*q)*s-q)/(1-b)

include h

theorem cancel (hb : b<1) (x : ℝ) :
    move q b (read q b x)=x ∧ read q b (move q b x)=x := by
  have ht := sub_pos.mpr h.upper
  have hn := sub_pos.mpr hb
  have hh := h.positive
  unfold move read
  constructor <;> field_simp <;> ring

theorem theta_eq (he : gap q c=b*(1-b)) :
    (opposite q c).θ= -b*(1-b)/((1-q)*(1+2*q)^2) := by
  have hq := h.lower
  have hk := sub_pos.mpr h.upper
  rw [eq_div_iff (by positivity)]
  unfold gap at he;linarith only [he]

theorem C_eq (he : gap q c=b*(1-b)) :
    (opposite q c).C=(-q*(1+q)-b*(1-b))/((1-q)*(1+2*q)^2) := by
  have hq := h.lower
  have hk := sub_pos.mpr h.upper
  rw [eq_div_iff (by positivity)]
  linarith only [h.relation,he]

theorem den (f y : ℝ) (hy : 0<y) :
    (vel (model (opposite q c).flipped) (rail (opposite q c).flipped (move q b f) y,y)).2=
      BautinMixed.D h.profile b (A q*y) f / ((1-q)*(1+2*q)*(A q)^2) := by
  have ha : 0<A q := h.hp.1
  have hq := h.positive
  have hk := sub_pos.mpr h.upper
  simp [vel,hom,model]
  unfold rail off dip g Params.flipped move BautinMixed.D profile
  simp only [show (opposite q c).q=q from rfl,show (opposite q c).A=A q from rfl]
  field_simp
  ring

set_option maxHeartbeats 1800000 in
theorem num (he : gap q c=b*(1-b)) (f y : ℝ) :
    res (opposite q c).flipped (move q b f) y=
      (1-b)*BautinMixed.E h.profile b (A q*y) f / ((1-q)*(1+2*q)^2*(A q)^2) := by
  have ha : 0<A q := h.hp.1
  have hq := h.positive
  have hk := sub_pos.mpr h.upper
  unfold res Params.k off dip g Params.flipped move BautinMixed.E BautinMixed.J
  simp only [show (opposite q c).q=q from rfl,show (opposite q c).A=A q from rfl,
    show h.profile.q=q from rfl,show h.profile.A=A q from rfl,show h.profile.ρ=A q from rfl]
  rw [h.e,h.j,h.C_eq he,h.theta_eq he]
  generalize h.profile.S=x
  generalize A q=z at ha ⊢
  field_simp
  ring

theorem terminal (he : gap q c=b*(1-b)) (hb : 1/2<b) (u : Flight (opposite q c).flipped) :
    slope u.b=move q b 1 := by
  have hq := h.positive
  have hk := sub_pos.mpr h.upper
  have hn := u.north.shape hk h.endneg
  change 0<slope u.b ∧ (1-q)*(slope u.b)^2-slope u.b=(opposite q c).C ∧
    2*(1-q)*slope u.b<1 ∧ _ at hn
  let m := move q b 1
  have hr : (1-q)*m^2-m=(opposite q c).C := by
    rw [h.C_eq he]
    unfold m move
    field_simp;ring
  have hl : 2*(1-q)*m<1 := by
    unfold m move
    field_simp
    linarith
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (show (slope u.b-m)*((1-q)*(slope u.b+m)-1)=0 by
    linarith only [hr,hn.2.1])).resolve_right ?_
  linarith only [hl,hn.2.2.1]

theorem initial (he : gap q c=b*(1-b)) :
    res (opposite q c).flipped (move q b (BautinArc.origin h.profile b)) 0=0 := by
  rw [h.num he,mul_zero]
  have hn : h.profile.A*BautinMixed.J h.profile≠0 := (BautinArc.weight h.profile).ne'
  have hv : BautinMixed.E h.profile b 0 (BautinArc.origin h.profile b)=0 := by
    unfold BautinMixed.E BautinArc.origin
    rw [mul_div_cancel₀ _ hn]
    ring
  rw [hv,mul_zero,zero_div]
end Chambers.Bautin.Wide
