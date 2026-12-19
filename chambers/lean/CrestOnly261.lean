import CrestPin261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}

variable {s z:Plane}
theorem rise (h:Area p) (hc:0<p.C) (hy:p.A<y) (hr:0≤p.R y):0<slope p y:=
  tips (by linarith only [h.large]) h.t_pos hc h.pos hy h.end_slope (h.R_A.trans hr)
theorem once (h:Area p) (hc:0<p.C) (hy:p.A<y) (hr:p.R y=0) (hu:y<u):p.R u≠0:=by
  intro he
  have hd:=h.pos.trans hy
  have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos
    (by rw [(slope_deriv p hd.ne').deriv];exact rise h hc hy hr.ge) hr
  obtain ⟨b,hb,ht⟩:=((show ∀ᶠ b in 𝓝[>] y,b∈Ioo y u from Ioo_mem_nhdsGT hu).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hl:=sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hb.1)))
  have H:ContinuousOn p.R (Icc y u):=fun z hz=>
    (slope_deriv p (hd.trans_le hz.1).ne').continuousAt.continuousWithinAt
  obtain ⟨v,hv,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨b,Ioo_subset_Icc_self hb⟩ H
  have hw:0<p.R v:=hl.trans_le (hmax (Ioo_subset_Icc_self hb))
  have hj:y<v:=lt_of_le_of_ne hv.1 fun e=>hw.ne' (e ▸ hr)
  have hj':v<u:=lt_of_le_of_ne hv.2 fun e=>hw.ne' (e.symm ▸ he)
  have hi:IsLocalMax p.R v:=hmax.isLocalMax (Icc_mem_nhds hj hj')
  exact (rise h hc (hy.trans hj) hw.le).ne' (hi.hasDerivAt_eq_zero (slope_deriv p (hd.trans hj).ne'))

theorem Tip.only (ht:Tip p s) (h:Area p) (hc:0<p.C) (hz:p.field.eval z=0) (hv:p.A<z.2):z=s:=by
  obtain ⟨_,hx,hr,_⟩:=Ascend.Basin.axis_zero h hz
  obtain ⟨_,hy,hu,_⟩:=Ascend.Basin.axis_zero h ht.2.1
  have hys:z.2=s.2:=le_antisymm (le_of_not_gt fun hh=>once h hc ht.1 hu hh hr)
    (le_of_not_gt fun hh=>once h hc hv hr hh hu)
  exact Prod.ext (by rw [hx,hys,hy]) hys
theorem up_trace (h:Area p) (he:p.field.eval z=0) (hy:0<z.2):
    0<p.field.trace z ↔ p.A<z.2:=by
  rw [(Ascend.Basin.axis_zero h he).2.2.2.2,Params.h,lt_div_iff₀ hy,zero_mul]
  exact ⟨fun ht=>sub_pos.mp (pos_of_mul_pos_left ht (by linarith)),fun ht=>mul_pos (sub_pos.mpr ht) (by linarith)⟩
end Chambers.Crest