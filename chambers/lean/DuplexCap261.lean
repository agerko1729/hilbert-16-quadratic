import DuplexBay261

/-! Uniform strict return above an explicit intercept.
The intercept offset is unchanged by increasing the
constant in the first velocity. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles
variable {p : Params} {b : Positive.Profile}
def cap (p : Params) := 2*(1+p.A)
def diff (p : Params) := (p.R (-1)-p.R p.A)/(1+p.A)
def limit (p : Params) := cap p*(-p.C*(cap p+1)+|diff p|)

theorem ceiling (h : Bay p) (hb : One.SourceDomain p b) : b.ρ<cap p := by
  unfold cap
  rcases le_or_gt p.A (One.index p) with ha|ha
  · have he : One.index p<2 := (div_lt_iff₀ h.q).mpr (by unfold Params.k;linarith only [hb.q])
    have hv : 0≤One.index p*p.A := (mul_pos (h.A.trans_le ha) h.A).le
    have hn : Real.sqrt (One.index p*p.A)≤1+p.A := by
      nlinarith only [h.A,Real.sq_sqrt hv,mul_lt_mul_of_pos_right he h.A,sq_nonneg p.A]
    linarith only [hb.lower ha,hn,h.A]
  linarith only [hb.upper ha]

theorem force_scale (h : Bay p) (hb : Positive.Represents p b) : b.u≤ -p.C := by
  have hm := hb.correction_eq 0
  have hv := hb.correction_eq 1
  have hh := hb.correction_eq (-1)
  unfold Positive.correction at hm hv hh
  have ht : b.u+p.θ=0 := by linarith only [hm,hv,hh]
  unfold Params.θ at ht
  have ha := h.q; have hk := h.k
  linarith only [ht,show 0≤p.q*(1+p.q)/(p.k*(1+2*p.q)^2) by positivity]

theorem intercept (h : Bay p) (hs : Positive.Represents p b) (hd : 0<b.d) (hb : One.SourceDomain p b) :
    p.R p.A<limit p := by
  have he := ceiling h hb
  have hp : b.d<cap p := by unfold Positive.Profile.d;linarith only [b.A_pos,he]
  have hu := force_scale h hs
  have ho : diff p=b.u*(b.s-b.d) := by
    unfold diff
    rw [offset hs,mul_assoc,mul_div_cancel_left₀ _ (by linarith only [h.A])]
  have hv : b.u*(p.A+b.S)≤ -p.C*(cap p+1)+|diff p| := by
    have ht := mul_le_mul hu (show b.ρ+1≤cap p+1 by linarith only [he])
      (by linarith only [b.ρ_pos]) (neg_nonneg.mpr h.C.le)
    unfold Positive.Profile.s Positive.Profile.d at ho
    rw [hs.A] at ho
    linarith only [ht,ho,le_abs_self (diff p)]
  rw [(levels hs).1,limit,mul_comm b.u b.d,mul_assoc]
  exact (mul_lt_mul_of_pos_right hp (mul_pos b.u_pos (add_pos h.A b.S_pos))).trans_le
    (mul_le_mul_of_nonneg_left hv (hd.trans hp).le)

def Clear (p : Params) := p.q≤1/3 ∨ diff p≤0 ∨ limit p≤p.R p.A
theorem Hub.strict (h : Hub p) (hb : Clear p) {m : Plane} (he : p.field.eval m=0) (hm : 0<m.2) :
    Strict p.field m := by
  intro G hG P x hP
  have h' := (Tests.sides h.toBay.range he hm hP.1 hG).1
  by_contra! hn
  obtain ⟨b,hb',hd,hv⟩ := necessary h.toBay.range h.q h.k h.gap h.front h' hP hn
  rcases hb with hb|hb|hb
  · exact hb.not_gt hv.q
  · exact hb.not_gt (div_pos (sub_pos.mpr (asymmetric hb' hv)) (add_pos zero_lt_one h.A))
  exact hb.not_gt (intercept h.toBay hb' hd hv)

end Chambers.Fence.Two
