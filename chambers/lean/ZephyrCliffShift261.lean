import ZephyrCliffZone261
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

theorem shift (h:Air p) (w:Mark p) (hv:5<Focused.strength p) (hz:Ascend.score p=0) (hk:Direction p k):
    ∀ᶠq:ChartZ×ℝ in 𝓝 (codeP p,0),Rig 1 true (param q.1)→0<q.2→Ready (path k q.1 q.2)∧Prior (path k q.1) q.2:=by
  obtain ⟨a,ha⟩:=Basin.Vale.pin w
  obtain ⟨H⟩:=(Basin.Vale.point_trace w).sectionFlow
  obtain ⟨L,hL,hW⟩:=zone h w ha H hk
  have hg:Chambers.Hopf.first (model p) (vertex p)=0:=(Basin.Vale.grade_eq_zero w).mp (w.grade.trans hz)
  obtain ⟨J,hJ,hg⟩:=Basin.Vale.second_range w hg hv hL
  have hs:∀ᶠv in 𝓝 (codeP p),Basin.Vale.Core (param v) (a (patch v)) J:=by
    have he:=(patch_reg (v:=codeP p) (by simpa using h.toSun)).continuousAt.tendsto
    rw [patch_start] at he
    exact he.eventually (hg.2.1.stays w ha)
  have hh:Tendsto (fun q:ChartZ×ℝ=>path k q.1 q.2) (𝓝 (codeP p,0)) (𝓝 (codeP p)):=by
    simpa only [start] using (path_reg k).continuous.tendsto (codeP p,0)
  have hT:Continuous (test k):=test_reg.comp (continuous_const.prodMk continuous_id)
  have ho:Open (param (codeP p)):=by simpa using at_weak h w.toArea hz
  filter_upwards [hh.eventually ho.near,hh.eventually (tall h w.toArea hz hg.1),hW,continuousAt_fst.eventually hs,
    hh.eventually (hT.continuousAt.eventually hk.permit.near)] with q ho ht hu he hT hq hr
  have hd:(path k q.1 q.2).2.2.2<0:=(sub_lt_self _ (mul_pos hr hk.sink)).trans hq.height
  refine ⟨⟨ho,hd,?_⟩,path_prior hT hd.le⟩
  intro m hm hm' x hx
  rcases le_total J x with hh|hh
  · exact ht ho hd _ _ hh hx
  obtain ⟨i,j,hi⟩:=hq
  have hj:=hu.1.eq hi.good hi.up hi.zero
  rw [hj] at hi
  have hf:=small_sign hi he ⟨hx.ray.pos,hh⟩
  have hh:=hu.2.2 x ⟨hx.ray.pos,hh.trans hJ.le⟩ hr hf
  rw [←hu.2.1.eq ho.toGood hm hm'] at hh
  exact (hh.ne (sub_eq_zero.mpr hx.fix)).elim
end Chambers.Ascend.Dune.Zephyr.Cliff