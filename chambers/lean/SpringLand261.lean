import SpringStop261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
structure Land (f:Coeff) (p:Raw) (M N:ℝ) (m:Plane):Prop extends Stop f p M N where
  here:∃ᶠ u in 𝓝 ((0:ℝ),m),carries f (slide p N u.1) u.2
theorem toField (p:Raw) (N:ℝ):Tendsto (line p N) (𝓝 0) (𝓝 p.make):=by
  simpa using (grade p N).continuous.tendsto 0
theorem Stop.endmark (h:Stop f p M N):∃m,Land f p M N m:=by
  obtain ⟨R,_,hR⟩:=Zeros.uniform_bound (leading_of_good_infinity (SaddleForm.infinity_good h.family.degree))
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp h.approach
  choose w hw using show ∀n,∃m,carries f (slide p N (v n)) m from hv
  have hh:∃ᶠ n in atTop,w n∈Metric.closedBall 0 R:=by
    apply Eventually.frequently
    filter_upwards [((toField p N).comp ht).eventually hR] with n hn
    exact hn (hw n).1.1.zero
  obtain ⟨m,_,s,hs,he⟩:=(isCompact_closedBall _ _).tendsto_subseq' hh
  refine ⟨m,h,((ht.comp hs.tendsto_atTop).prodMk_nhds he).frequently (.of_forall fun n=>hw (s n))⟩
namespace Land
variable (h:Land f p M N m)
include h
theorem seen:∃ᶠ u in 𝓝 (p.make,m),Corners.Loaded 2 u.1 u.2 ∧ 0<tr u.1 u.2 ∧ JoinedIn U f u.1:=
  (((toField p N).comp continuous_fst.continuousAt.tendsto).prodMk_nhds continuous_snd.continuousAt.tendsto).frequently
    (h.here.mono fun _ a=>⟨a.1.1,a.1.2,a.2⟩)
theorem zero:vel p.make m=0:=by
  have hz:Continuous (fun a:Coeff×Plane=>vel a.1 a.2):=by unfold vel hom;fun_prop
  exact Surge.belongs (x:=(p.make,m)) (isClosed_eq hz continuous_const) (h.seen.mono fun _ hh=>hh.1.zero)
theorem up:0<m.2:=by
  have hp:0≤m.2:=Surge.belongs (x:=(p.make,m)) (isClosed_le continuous_const continuous_snd.snd)
    (h.seen.mono fun _ hh=>hh.1.pos.le)
  exact hp.lt_of_ne (h.family.root h.zero).1.symm
theorem nonneg:0≤tr p.make m:=Surge.belongs (x:=(p.make,m)) (isClosed_le continuous_const Zeros.tr_continuous)
  (h.seen.mono fun _ hh=>hh.2.1.le)
theorem bound:tr p.make m^2≤4*det p.make m:=by
  apply Surge.belongs (x:=(p.make,m)) (isClosed_le (Zeros.tr_continuous.pow 2) (continuous_const.mul Zeros.det_continuous))
  apply h.seen.mono
  intro u hh
  change tr u.1 u.2 ^ 2 ≤ 4*det u.1 u.2
  simpa only [field_trace,field_det] using (Surge.Loaded_good hh.1).2.le
theorem not_live (hv:Double p m):False:=by
  have hn:∀ᶠ v in 𝓝 (p.make,m),JoinedIn U p.make v.1:=continuousAt_fst.eventually (Duet.Hyper.near_join hv.1.live)
  obtain ⟨w,hw,hk⟩:=(h.seen.and_eventually hn).exists
  have he:(0:ℝ)∈course f p N:=by
    change ∃m,carries f (slide p N 0) m
    rw [begin]
    exact ⟨m,hv,hw.2.2.trans hk.symm⟩
  exact lt_irrefl _ (h.past 0 he)
theorem room (hp:0<tr p.make m):Corners.Room p.make m:=⟨h.family.degree,h.zero,by linarith only [h.bound,sq_pos_of_pos hp]⟩
end Land
end Chambers.Rock.Spring