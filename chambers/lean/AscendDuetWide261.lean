import AscendDuetCap261

/-! In the two-nest range the angular height bound and
    the lower profile cutoff control the entire short negative wing. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.One (index Pi level threshold)
open Fence.Two (Below)
variable {p : Params} {y : ℝ} {b : FourCycles.Positive.Profile}

structure Reach (p : Params) (b : FourCycles.Positive.Profile) : Prop extends Cold p b where
  cutoff : (1+2*index p)^2≤Pi b
  large : 1+p.q<p.A*p.k → 1+index p*p.A≤Pi b
  bound : B p*b.ρ*b.S≤p.A*J p

theorem left_k (w : LargerSide p) : 0<p.k := sub_pos.mpr w.right
theorem small (h : LargerSide p) (ha : p.A*p.k≤1+p.q) (hy : y<0) : 0≤N p y := by
  have hA := h.pos
  have hq := h.left
  have hk := sub_pos.mpr h.right
  rcases lt_or_ge 1 p.A with hh|hh
  · have he : 4*p.q*N p y = (1+p.q)*(2*p.q*y+(1-p.q)*(p.A-1))^2+
        (1-p.q)*(1+p.q-p.A*(1-p.q))*(p.A*(1+p.q)-(1-p.q)) := by unfold N;ring
    have hv : 0≤1+p.q-p.A*(1-p.q) := sub_nonneg.mpr ha
    have ht : 0<p.A*(1+p.q)-(1-p.q) := by nlinarith only [hh,hq,mul_pos hA hq]
    apply nonneg_of_mul_nonneg_right _ (show 0<4*p.q by positivity)
    rw [he];positivity
  have hv := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) hy.le
  rw [N,show (1-p.q)*(p.A-1)*(1+p.q)*y=(1-p.q)*(1+p.q)*((p.A-1)*y) by ring]
  positivity

theorem broad (h : LargerSide p) (ha : 1+p.q<p.A*p.k) : p.q≤1/3 ∨ threshold p≤p.p := by
  rcases le_or_gt p.q (1/3) with hl|hl
  · exact .inl hl
  right
  unfold threshold Params.k Params.p
  unfold Params.k at ha
  apply (le_div_iff₀ (add_pos zero_lt_one h.pos)).mpr
  nlinarith only [ha,hl,mul_lt_mul_of_pos_right hl h.pos]

theorem far (h : LargerSide p) (hb : FourCycles.Positive.Represents p b) (hd : b.d<0)
    (s : FourCycles.Saddle.Flights p) (ha : 1+p.q<p.A*p.k) : 1+index p*p.A<Pi b := by
  obtain ⟨hu,hv⟩ := (FourCycles.One.sink_occupation hb hd s).2.2.2 (broad h ha)
  apply lt_trans _ hv
  rw [FourCycles.One.level_eq h.hp h.left (left_k h),one_div,inv_div]
  have hi : 0 < index p := div_pos (left_k h) h.left
  have hp : p.A*(p.A-index p)<(1+p.A)^2 := by linarith only [h.pos,mul_pos h.pos hi]
  have hh := mul_lt_mul_of_pos_left hp hi
  rw [←mul_assoc] at hh
  linarith only [(lt_div_iff₀ (sub_pos.mpr hu)).mpr hh]

def denominator (p : Params) := p.k*(1+2*p.q)^2
theorem den_pos (h : LargerSide p) : 0<denominator p := mul_pos (left_k h) (sq_pos_of_ne_zero h.hp.2.2.2)

theorem Reach.top (h : Reach p b) : B p*Pi b<2 := by
  rw [Pi,h.repr.A,←mul_div_assoc,div_lt_iff₀ h.pos]
  linarith only [h.bound,mul_lt_mul_of_pos_left (bounds h.toLargerSide).2.2.2.1 h.pos]
theorem limit_four (w : LargerSide p) (hc : B p*Pi b<2) : Pi b<4 := by
  by_contra! hn
  have he := (bounds w).1
  linarith only [hc,he,mul_le_mul_of_nonneg_left hn (show 0≤B p by linarith)]
theorem high_q (w : LargerSide p) (hh : (1+2*index p)^2≤Pi b) (ht : Pi b<4) : 2/3<p.q := by
  have hk : index p<1/2 := by nlinarith only [hh,ht]
  have hu := (div_lt_iff₀ w.left).mp hk
  unfold Params.k at hu
  linarith only [hu]
theorem Reach.high_q (h : Reach p b) : 2/3<p.q := Duets.high_q h.toLargerSide h.cutoff (limit_four h.toLargerSide h.top)

theorem Reach.wide (h : Reach p b) (ha : 1+p.q<p.A*p.k) :
    index p*p.A<3 ∧ 8/9<4*denominator p*b.u := by
  have w := h.toLargerSide
  have he := h.large ha
  have hv := limit_four w h.top
  have hk : 2 < index p*p.A := by
    rw [index,div_mul_eq_mul_div,lt_div_iff₀ h.left]
    linarith only [ha,h.right]
  have hl : 3<Pi b := by linarith only [he,hk]
  have hb := (bounds w).1
  have ht : B p<2/3 := by linarith only [mul_lt_mul_of_pos_left hl (show 0<B p by linarith),h.top]
  refine ⟨by linarith only [hv,he],?_⟩
  have hd := den_pos w
  have hr : denominator p*unit p=1-B p := by
    unfold B
    change denominator p*(τ p/denominator p)=_
    rw [mul_div_cancel₀ _ hd.ne'];ring
  rw [h.repr.u_eq,theta w,show 4*denominator p*(B p*unit p)=4*B p*(denominator p*unit p) by ring,hr]
  nlinarith only [mul_pos (sub_pos.mpr ht) (show 0<B p-1/3 by linarith only [hb])]

theorem coldReach (w : Cold p b) (hd : b.d<0) (s : FourCycles.Saddle.Flights p) (hc : Ceiling p b) :
    Reach p b := by
  have he := (FourCycles.One.sink_occupation w.repr hd s).1
  rw [FourCycles.One.cutoff_eq w.repr] at he
  exact ⟨w,he.le,fun ha => (far w.toLargerSide w.repr hd s ha).le,hc.le⟩

end Chambers.Ascend.Duets
