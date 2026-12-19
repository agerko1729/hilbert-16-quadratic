import SkiesWillowEarly261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Willow
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Sycamore (Tile match_fit)

open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Joint (loc)

open Holly (Touch Drift Below Span Vessel Band Ticket Top)
open Juniper (Good)
open Motion (Q)
variable {a:Base→Plane} {q k:Base} {D:Point→ℝ}

local notation "Solo" => Holly.Alone

theorem above (hc:Chart p a x D) (hh:Close v f b p a x y (Front p a)):
    ∀ᶠt in 𝓝[>] x,0≤D (t,base p):=by
  obtain ⟨U,hU,hj⟩:=zone (P:=fun r q=>Face p a D q r) hc.see
  obtain ⟨l,u,hlu,hlt⟩:=mem_nhds_iff_exists_Ioo_subset.mp hU
  filter_upwards [Ioo_mem_nhdsGT hlu.2] with t ht
  have hk:ContinuousAt (fun q:Base=>D (t,q)) (base p):=
    (hj.self_of_nhds t (hlt ⟨hlu.1.trans ht.1,ht.2⟩)).diff.continuousAt.comp (f:=fun q=>(t,q)) (continuousAt_const.prodMk continuousAt_id)
  by_contra! he
  have hm:∀ᶠz:Site in 𝓝 (loc p x,y),z∉area v f b p a (Front p a):=by
    filter_upwards [continuousAt_fst.snd.eventually hj,continuousAt_fst.snd.eventually (hk.eventually_lt_const he),
      continuousAt_fst.fst.eventually (Ioo_mem_nhds hlu.1 ht.1)] with z hj he ht' hz
    have hf:Cross (fit p z.1.2) (a z.1.2) z.1.1:=hz.1
    have ha (r)(hr:r∈Icc z.1.1 t):Face p a D z.1.2 r:=hj r (hlt ⟨ht'.1.trans_le hr.1,hr.2.trans_lt ht.2⟩)
    exact he.not_gt (signs hz.2.one hf.ray.pos ht'.2 ha ((ha _ (left_mem_Icc.mpr ht'.2.le)).level hf).ge)
  exact (mem_closure_iff_frequently.mp hh) hm

theorem decrease (hL:L<R) (hd:∀t∈Icc L R,DifferentiableAt ℝ D (t,q))
    (hs:∀t∈Ioo L R,col D rad (t,q)<0):D (R,q)<D (L,q):=by
  have hh:StrictAntiOn (fun t=>D (t,q)) (Icc L R):=by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t ht=>(sliceD (hd t ht)).continuousAt.continuousWithinAt)
    intro t ht
    rw [(sliceD (hd _ (interior_subset ht))).deriv]
    rw [interior_Icc] at ht;exact hs t ht
  exact hh (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL
theorem second (h:AnalyticAt ℝ D (x,q)) (hz:D (x,q)=0) (hr:col D rad (x,q)=0)
    (hl:∀ᶠt in 𝓝[<] x,D (t,q)≤0) (hu:∀ᶠt in 𝓝[>] x,0≤D (t,q)):Q D (x,q) rad rad=0:=by
  let g:=fun t=>col D rad (t,q)
  have hd:HasDerivAt g (Q D (x,q) rad rad) x:=Motion.col_D h ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ q)) rfl
  have hf:∀ᶠt in 𝓝 x,DifferentiableAt ℝ D (t,q):=
    ((continuousAt_id.prodMk continuousAt_const).eventually h.eventually_analyticAt).mono fun _ he=>he.differentiableAt
  obtain ⟨L,R,hx,hD⟩:=mem_nhds_iff_exists_Ioo_subset.mp hf
  rcases lt_trichotomy (Q D (x,q) rad rad) 0 with hh|hh|hh
  · have hj:∀ᶠt in 𝓝[>] x,g t<0:=by
      filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.fun_neg.deriv.trans_gt (neg_pos.mpr hh)) (neg_eq_zero.mpr hr)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he ht
      rw [sign_pos (sub_pos.mpr (show x<t from ht))] at he
      exact neg_pos.mp (sign_eq_one_iff.mp he)
    obtain ⟨b,hb,hh⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hj.and hu)
    obtain ⟨z,hz',hR⟩:=exists_between (lt_min (show x<b from hb) hx.2)
    have hg:=decrease hz' (fun t ht=>hD ⟨hx.1.trans_le ht.1,ht.2.trans_lt (hR.trans_le (min_le_right ..))⟩)
      (fun t ht=>(hh ⟨ht.1,ht.2.trans (hR.trans_le (min_le_left ..))⟩).1)
    exact ((hg.trans_eq hz).not_ge (hh ⟨hz',hR.trans_le (min_le_left ..)⟩).2).elim
  · exact hh
  have hj:∀ᶠt in 𝓝[<] x,g t<0:=by
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv.trans_gt hh) hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he ht
    rw [sign_neg (sub_neg.mpr (show t<x from ht))] at he
    exact sign_eq_neg_one_iff.mp he
  obtain ⟨b,hb,hh⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (hj.and hl)
  obtain ⟨z,hL,hz'⟩:=exists_between (max_lt (show b<x from hb) hx.1)
  have hg:=decrease hz' (fun t ht=>hD ⟨((le_max_right ..).trans_lt hL).trans_le ht.1,ht.2.trans_lt hx.2⟩)
    (fun t ht=>(hh ⟨((le_max_left ..).trans_lt hL).trans ht.1,ht.2⟩).1)
  exact ((hz.symm.trans_lt hg).not_ge (hh ⟨(le_max_left ..).trans_lt hL,hz'⟩).2).elim
end Chambers.Skies.Median.Haven.Willow