import SkiesCoastRatio261
import AscendFullZeros261
open Set
noncomputable section
namespace Chambers.Skies.Median.Coast
open FourCycles (Params)
open Fence.Two (value)
variable {p:Params} {m:Plane}
theorem Row.alpha (r:Row p) (ha:0<p.A) (hc:p.C<0):∃u>0,p.α=u*(p.A-r.d):=by
  have ht:=r.quad p.A
  rw [value ha.ne'] at ht
  have hv:=r.right.trans ha
  have hb:=r.bc.trans hv
  have hu:=mul_pos (mul_pos (mul_pos (neg_pos.mpr hc) (sub_pos.mpr (r.ab.trans hb))) (sub_pos.mpr hb)) (sub_pos.mpr hv)
  refine ⟨_,div_pos hu (mul_pos (sq_pos_of_pos ha) (add_pos zero_lt_one ha)),?_⟩
  unfold Params.α
  field_simp
  linear_combination -ht
theorem Row.source (r:Row p) (h:p.saddleRange) (hc:p.C<0) (hz:p.field.eval m=0)
    (he:m.2=r.d) (ht:0<p.field.trace m):p.α<0:=by
  obtain ⟨u,hu,hv⟩:=r.alpha h.1 hc
  rw [(axis h hz).2.2.2,Params.h,he] at ht
  have hh:=pos_of_mul_pos_left ((div_pos_iff_of_pos_right r.top).mp ht) (add_pos zero_lt_one r.top).le
  rw [hv];exact mul_neg_of_pos_of_neg hu (sub_neg.mpr (sub_pos.mp hh))

open FourCycles FourCycles.One FourCycles.Saddle in
theorem Row.rep_strict (r:Row p) (w:Ascend.LargerSide p) (hz:p.field.eval m=0) (he:m.2=r.d)
    (ht:0<p.field.trace m) {G:Orbit} {P:ℝ→ℝ} {x:ℝ}
    (hG:G⊆upperHalfPlane) (hP:ReturnAt p.field G P x)
    (hb:∃b:Positive.Profile,Positive.Represents p b):deriv P x<1:=by
  by_contra! hn
  obtain ⟨b,h⟩:=hb
  have ha:=r.source w.hp w.down hz he ht
  have hs:=mul_neg_of_pos_of_neg (add_pos zero_lt_one w.pos) ha
  rw [h.shift_eq] at hs
  have hd:=pos_of_mul_neg_right (neg_of_mul_neg_left hs (add_pos w.pos b.S_pos).le) (neg_nonpos.mpr b.u_pos.le)
  obtain ⟨hS,hc,hv⟩:=ChamberInputs.positive_source_domain w.hp h hd hG hP hn
  have hr:p.A≤b.ρ:=by unfold Positive.Profile.d at hd;rw [h.A] at hd;linarith only [hd]
  have hf:Ascend.FullBox p b:=by
    refine ⟨h,hr,by rw [←cutoff_eq h];exact hS.le,?_⟩
    rcases hv with h₁|⟨h₁,_,h₂,h₃⟩
    · exact .inl (Ascend.Box.of_domain h hd h₁)
    exact .inr ⟨h₁,h₂.le,h₃.le⟩
  exact (hf.opposite ⟨r.left.le,r.right⟩).ne' r.rc

theorem Row.strict (r:Row p) (w:Ascend.LargerSide p) (hz:p.field.eval m=0) (he:m.2=r.d)
    (ht:0<p.field.trace m) (hb:0≤p.β):Fence.Strict p.field m:=by
  intro G hs P x hP
  have hG:=FourCycles.Confinement.upper_orbit hP.1 hs hz (he.symm ▸ r.top)
  obtain ⟨L,_,v,_⟩:=FourCycles.Saddle.flights_of_return w.hp hG hP
  apply r.rep_strict w hz he ht hG hP
  exact ChamberInputs.larger_represents w.pos w.left (sub_pos.mpr w.right) w.theta hb (v.paired w.hp).matched
end Chambers.Skies.Median.Coast