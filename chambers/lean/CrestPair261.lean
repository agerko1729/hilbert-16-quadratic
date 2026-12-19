import CrestTail261
import CrestWork261
import CrestPulse261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}
namespace Below
variable {m:Plane}
variable {q a c:ℝ}
open Bautin (model)
open Transfer (op)
variable {z:Plane}

open Transfer (Pulse)
variable {s:Plane} {i:ℝ}
theorem meet (h:Area p) (hm:m∈p.field.good) (hy:0<m.2) (he:p.α=0):p.A=m.2:=by
  have hh:1+p.A≠0:=by linarith only [h.pos]
  have hr:p.R p.A=0:=by simpa [Params.α,div_eq_zero_iff,hh] using he
  obtain ⟨_,_,hk,ht,_⟩:=Ascend.Basin.axis_zero h hm.1
  have hd:=FourCycles.good_det hm
  rw [ht] at hd
  exact h.unique h.pos hy (hk.trans hr.symm) h.end_slope.le
    (neg_of_mul_pos_right hd (neg_nonpos.mpr hy.le)).le
theorem pulse (h:Area p) (hq:p.q<0) (hs:Tip p s) (hm:m∈p.field.good) (hy:0<m.2)
    (ht:p.field.trace m≤0) (hp:0<a) (hb:a≤1-2*p.q):Nonempty (Pulse p m s (charge p.q a)):=by
  have hr: p.R s.2=0:=(Tests.data h.range hs.2.1 (h.pos.trans hs.1)).1
  obtain ⟨c,hc⟩:=choose h hq hs.1 hr hm.1 hy ht hp hb
  refine ⟨work p a c s.2,sum p a c s.2,by simp [work,hs.2.1],fun _ hz=>fine_work hz,?_,Rate.last,
    hc.rate,?_,fun _ he=>hc.fine he⟩
  · intro z hz
    rw [power_fee h.bank.ne' hz]
    have he:=lump h.pos hs.1 hr hz
    unfold sum
    linear_combination -c*z.2^p.q*he
  intro y hy' hu
  exact (hc.value_sign hy' hu).imp_right fun hh=>⟨hh.1,hh.2.1.trans (meet h hm hy hh.2.2)⟩

theorem normal (hy:0<y) (ha:a≠0):a⁻¹*charge q a y=y^(2*q+a):=by
  unfold charge
  rw [Real.rpow_add hy,show 2*q=q+q by ring,Real.rpow_add hy]
  field_simp
theorem power_pulse (h:Area p) (hq:p.q<0) (hs:Tip p s) (hm:m∈p.field.good) (hy:0<m.2)
    (ht:p.field.trace m≤0) {e:ℝ} (he:e∈Icc 0 1):Nonempty (Pulse p m s (fun y=>y^e)):=by
  have ha:0<e-2*p.q:=by linarith only [hq,he.1]
  obtain ⟨d⟩:=pulse h hq hs hm hy ht ha (sub_le_sub_right he.2 _)
  exact ⟨(d.mul (inv_pos.mpr ha) (h.pos.trans hs.1)).cost (fun y hy=>by
    rw [normal hy ha.ne',show 2*p.q+(e-2*p.q)=e by ring])⟩
theorem unit_pulse (h:Area p) (hq:p.q<0) (hs:Tip p s) (hm:m∈p.field.good) (hy:0<m.2)
    (ht:p.field.trace m≤0):Nonempty (Pulse p m s (fun _=>1)):=by
  obtain ⟨d⟩:=power_pulse h hq hs hm hy ht (left_mem_Icc.mpr zero_le_one)
  exact ⟨d.cost (fun y _=>Real.rpow_zero y)⟩
theorem twin (h:Area p) (hq:p.q<0) (hs:Tip p s) (hm:m∈p.field.good) (hy:0<m.2)
    (ht:p.field.trace m≤0) (hi : 0 ≤ i):Nonempty (Pulse p m s (fun y => y + i)):=by
  obtain ⟨a⟩:=power_pulse h hq hs hm hy ht (right_mem_Icc.mpr zero_le_one)
  obtain ⟨b⟩:=unit_pulse h hq hs hm hy ht
  exact ⟨(a.add b hi (h.pos.trans hs.1)).cost (fun y _=>by simp)⟩
end Below
end Chambers.Crest