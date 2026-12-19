import ZephyrCliffShift261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}
open Skies.Median.Haven.Hazel (pushes bare)
local notation "DataV" => Skies.Median.Haven.Hazel.Data
open Course (Lift)
open Plateau (Permit Head)
variable {k:Base}
open Basin (Mark Patch)
open Basin.Vale (Pin)
open FourCycles.Confinement (Signed HasRay)
variable {a:Patch→Plane} {H:Signed (field (model p)) (vertex p)}

theorem mixed (h:Air p) (w:Mark p) (hv:5<Focused.strength p) (hz:Ascend.score p=0)
    (ht:Touch 1 true f (codeP p)):Home f:=by
  have hr:Head p:=⟨h.toSun,h.level,h.away,hz,h.angle.le,w.high,hv⟩
  obtain ⟨k,hk⟩:=select h hr
  have ho:Open (param (codeP p)):=by simpa using at_weak h w.toArea hz
  have hh:Tendsto (fun q:ChartZ×ℝ=>path k q.1 q.2) (𝓝 (codeP p,0)) (𝓝 (codeP p)):=by
    simpa only [start] using (path_reg k).continuous.tendsto (codeP p,0)
  obtain ⟨T,hT,hg⟩:=Motion.duration ((shift h w hv hz hk).and (hh.eventually (ho.near.and (available ho h.height))))
  obtain ⟨t,ht',hj⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 T from Ioo_mem_nhdsGT hT).and (hk.wins h w hz)).exists
  have hT:=Ioo_subset_Icc_self ht'
  have hu:=hg.self_of_nhds t hT
  have he:Continuous (fun v=>path k v t):=by unfold path;fun_prop
  have hz:ContinuousAt (fun v=>alt (path k v t)) (codeP p):=
    (alt_ct hu.2.1.toSun).comp (f:=fun v=>path k v t) (x:=codeP p) he.continuousAt
  obtain ⟨v,hs,hg,hz⟩:=(ht.and_eventually (hg.and (hz.eventually_lt_const hj))).exists
  have hS:Stays 1 true f (param (path k v 0)):=by rw [start];exact hs
  have hC:Continuous (path k v):=by unfold path;fun_prop
  have hG:=travel hS hC (fun u hu=>(hg _ (Ioc_subset_Icc_self hu)).1 hs.1 hu.1) _ hT
  exact (hg _ hT).2.2.done hG ((scoreH (hg _ hT).2.1.toSun).trans_lt hz)
theorem home (w:Air p) (ha:Basin.Area p) (hz:Ascend.score p=0) (ht:Touch 1 true f (codeP p)):Home f:=by
  have hp:Mark p:=⟨ha,w.level⟩
  rcases ha.strength.eq_or_lt with he|he
  · have hf:Chambers.Hopf.first (model p) (vertex p)=0:=(Basin.Vale.grade_eq_zero hp).mp (hp.grade.trans hz)
    exact Cove.home w (w.calm (Basin.Vale.septic_mismatch hp ⟨hf,he.symm⟩)) ht
  exact mixed w hp he hz ht
end Chambers.Ascend.Dune.Zephyr.Cliff