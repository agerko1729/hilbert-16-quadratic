import AscendDuneGladeWide261
import AscendDuneGladeBring261
import AscendDuneGladeParallel261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Arch.Arc.Loom (Scene Fold Road route)
open Motion (col)
open Joint (loc)
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p)) {v:Plane}
variable {u:Shelf.Site} {w:Shelf.Site×ℝ}


theorem push_way (h:Facet p m x) (hA:0<v.1) (ho:Opens p (speed r v (codeP p,0)))
    (hr:rise p (speed r v (codeP p,0))<0):∃T>0,∀ᶠu in 𝓝 (codeP p),Ice (travel r v u 0) → Pass r v u T:=by
  have hv:∀ᶠw in 𝓝 (codeP p,0),Facet (point r v w) (spot r v w) (size r v w) ∧
      ContinuousAt (place r v) w∧DifferentiableAt ℝ (action r v) w∧
      Opens (point r v w) (speed r v w)∧rise (point r v w) (speed r v w)<0:=by
    filter_upwards [faces_near r (v:=v) h,(close r (v:=v) h).eventually_analyticAt,
      (motion r (v:=v) h).eventually_analyticAt,sets r ho h hr] with w he hc hd hV
    exact ⟨he,hc.continuousAt,hd.differentiableAt,hV⟩
  obtain ⟨T,hT,hU⟩:=boxTime hv
  refine ⟨T,hT,?_⟩
  filter_upwards [hU] with u hu hh
  let g:=travel r v u
  have he t (ht:t∈Icc 0 T):Facet (g t) (seat r v u t) (reach r v u t):=(hu _ ht).1
  have hd t (ht:t∈Icc 0 T):Course.Track g (speed r v (u,t)) 1 t:=track r (hu _ ht).2.2.1 hA
  have hi:StrictMonoOn (fun t=>-H (g t)) (Icc 0 T):=increasing
    (j:=fun t=>-rise (g t) (speed r v (u,t))) (fun t ht=>⟨(rises (hd t ht)).fun_neg,neg_pos.mpr (hu _ ht).2.2.2.2⟩)
  refine ⟨he,fun _ ht=>(hu _ ht).2.1,?_,?_⟩
  · intro t ht
    have hc:=he t (Ioc_subset_Icc_self ht)
    have hf:H (g t)<H (g 0):=neg_lt_neg_iff.mp (hi ⟨le_rfl,hT.le⟩ (Ioc_subset_Icc_self ht) ht.1)
    rw [H_eq hc.toSun,H_eq (he 0 ⟨le_rfl,hT.le⟩).toSun] at hf
    exact hc.toGood.heat (b:=true) hc.edge.pos hc.edge.zero (hf.trans_le hh)
  rintro t ht hB ⟨j⟩
  have hc:=he t (Ioc_subset_Icc_self ht)
  refine passive (hd _ (Ioc_subset_Icc_self ht)) j (hc.toSun.large hc.angle)
    (hu _ (Ioc_subset_Icc_self ht)).2.2.2.1 ?_
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact ⟨(he s ⟨hs.1.le,hs.2.le.trans ht.2⟩).toGood,hB s hs⟩

theorem after_neg {g:ℝ→ℝ} (hd:HasDerivAt g s 0) (hh:s<0) (hz:g 0=0):∀ᶠt in 𝓝[>] (0:ℝ),g t<0:=by
  have hv:=eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.fun_neg.deriv.trans_gt (neg_pos.mpr hh)) (by rw [hz,neg_zero])
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht hs
  exact neg_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hs))))

include r in
theorem east (w:BasePoint p m) (h:Facet p m x) (hv:p.α=0) (hb:b<1) (hf:bud f p x) (hU:p.A<t):
    ∃c m x,Pin f c m x ∧ c.q=p.q ∧ c.C=p.C ∧ c.A∈Ioo p.A t ∧ Free b c ∧ Gap c<Gap p:=by
  obtain ⟨v,hv',hH,hG,hO⟩:=weak_way r w h hv
  obtain ⟨T,hT,hV⟩:=push_way r h hv' hO hH
  have hJ:=shrink_time hT (bring r h hf w.ice hV)
  let g:=travel r v (codeP p)
  have he:g 0=p:=begin r h
  have hd:Course.Track g (speed r v (codeP p,0)) 1 0:=track r (motion r h).differentiableAt hv'
  have hr:=yields hd
  rw [he] at hr
  have hz:boundG (g 0) (Gap p)=0:=by rw [he,boundG,level w.toSun];ring
  have ht:ContinuousAt (fun s:ℝ=>(codeP p,s)) 0:=by fun_prop
  have hP:=((swim r (v:=v) h).comp ht).eventually ((w.inner hb (w.center hv h.edge h.flat).le).near w.toSun)
  have hA:∀ᶠs in 𝓝 (0:ℝ),(g s).A<t:=hd.A.continuousAt.eventually_mem (Iio_mem_nhds (by rw [he];exact hU))
  obtain ⟨s,hs,hj,hr,hp,hA⟩:=(eventually_mem_nhdsWithin.and (hJ.and ((after_neg hr hG hz).and
    ((hP.and hA).filter_mono nhdsWithin_le_nhds)))).exists
  have hw:Sun (g s):=hj.toSun
  refine ⟨g s,_,_,hj,(hd.q s).trans (congrArg Params.q he),(hd.C s).trans (congrArg Params.C he),
    ⟨?_,hA⟩,hp hw,?_⟩
  · unfold g travel;rw [A_line];exact lt_add_of_pos_right p.A (mul_pos hv' hs)
  rw [boundG,level hw] at hr
  exact lt_of_mul_lt_mul_left (a:=(g s).A) (by linarith only [hr]) hw.pos.le

end Glade

end Chambers.Ascend.Dune
