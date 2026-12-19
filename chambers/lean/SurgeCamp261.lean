import SurgeMinimum261
import SurgeSecond261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
variable {f:Coeff}
theorem belongs {X:Type*} [TopologicalSpace X] {x:X} {s:Set X}
    (hc:IsClosed s) (he:∃ᶠ y in 𝓝 x,y∈s):x∈s:=hc.closure_subset (mem_closure_iff_frequently.mpr he)
theorem Loaded_good (hz:Corners.Loaded 2 f m):m∈(field f).good:=
  (FourCycles.disk_marks _).subset_good (Corners.positive_mark (n:=2) (congrArg Prod.snd hz.full) (by decide))
structure Camp (f:Coeff) (q C:ℝ) (r:Slice) (m:Plane):Prop extends Min f q C r where
  here:∃ᶠ u in 𝓝 (r,m),Carries f q C u.1 u.2
theorem Min.stay (h:Min f q C r):∃m,Camp f q C r m:=by
  obtain ⟨R,_,hR⟩:=Zeros.uniform_bound (leading_of_good_infinity (SaddleForm.infinity_good h.area.kind))
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp h.near
  choose w hw using show ∀n,∃m,Carries f q C (v n) m from hv
  have hh:∃ᶠ n in atTop,w n∈Metric.closedBall 0 R:=by
    apply Eventually.frequently
    filter_upwards [((cont q C r).continuousAt.tendsto.comp ht).eventually hR] with n hn
    exact hn (hw n).loaded.zero
  obtain ⟨m,_,s,hs,he⟩:=(isCompact_closedBall _ _).tendsto_subseq' hh
  refine ⟨m,h,((ht.comp hs.tendsto_atTop).prodMk_nhds he).frequently (.of_forall fun n=>hw (s n))⟩
namespace Camp
variable (h:Camp f q C r m)
include h
theorem nearField:∃ᶠ u in 𝓝 (F q C r,m),Corners.Loaded 2 u.1 u.2:=by
  have ha:ContinuousAt (fun a:Slice×Plane=>(F q C a.1,a.2)) (r,m):=
    ((continuous_iff_continuousAt.mpr (fun v=>(cont q C v).continuousAt)).comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
  exact ha.tendsto.frequently (h.here.mono fun _ hb=>hb.loaded)
theorem zero:vel (F q C r) m=0:=by
  have hz:Continuous (fun a:Coeff×Plane=>vel a.1 a.2):=by unfold vel hom;fun_prop
  exact belongs (x:=(F q C r,m)) (isClosed_eq hz continuous_const) (h.nearField.mono fun _ hh=>hh.zero)
theorem beyond:K r≤m.2:=belongs (x:=(r,m)) (isClosed_le continuous_fst.fst continuous_snd.snd)
  (h.here.mono fun _ hh=>hh.beyond.le)
theorem top:0<m.2:=h.area.k.trans_le h.beyond
theorem bound:tr (F q C r) m^2≤4*det (F q C r) m:=by
  apply belongs (x:=(F q C r,m)) (isClosed_le (Zeros.tr_continuous.pow 2) (continuous_const.mul Zeros.det_continuous))
  apply h.nearField.mono
  intro u hh
  change tr u.1 u.2 ^ 2 ≤ 4*det u.1 u.2
  simpa only [field_trace,field_det] using (Loaded_good hh).2.le
theorem limit: (m=root q r ∧ b r=0 ∧ tr (F q C r) m=0) ∨
    (K r<m.2 ∧ tr (F q C r) m<0):=by
  rcases h.beyond.eq_or_lt with he|he
  · have hm:=h.area.fixed h.zero he.symm
    have hb:=h.area.seat.mp (hm ▸ h.zero)
    exact .inl ⟨hm,hb,hm.symm ▸ h.area.flat hb⟩
  right; refine ⟨he,?_⟩
  rw [h.area.radial h.zero h.top]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sub_pos.mpr (h.area.zone.trans he)) (sub_pos.mpr he))) h.top
theorem room:Corners.Room (F q C r) m:=by
  refine ⟨h.area.kind,h.zero,?_⟩
  rcases h.limit with ⟨he,hb,_⟩|⟨_,he⟩
  · rw [he];exact h.area.good hb
  linarith only [h.bound,sq_pos_of_neg he]
theorem strong (ht:K r<m.2):0<b r:=by
  apply h.area.zero.lt_of_ne
  intro hb
  have he:=h.room.unique (h.area.seat.mpr hb.symm) (h.area.good hb.symm).le
  exact ht.ne (congrArg Prod.snd he)
end Camp
end Chambers.Rock.Surge