import SkiesHollyUnique261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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

variable {a r u:ℝ}

variable {d:ℝ}

open Sycamore (Tile match_fit)

open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Joint (loc)

structure Drift (p:Params) (m:Plane) where
  vessel:Vessel p m
  region:Area p
  coeffs:ℕ→Base
  tags:ℕ→Plane
  rad:ℕ→ℝ
  meets:∀n,Touch (fit p (coeffs n)) (tags n) (rad n)
  coeff:Tendsto coeffs atTop (𝓝 (base p))
  tag:Tendsto tags atTop (𝓝 m)
def Series.drift (h:Series v f b p m y):Drift p m:=⟨h.band.toVessel,h.area,fun n=>(h.data n).1,h.marks,
  fun n=>(h.valid n).meet.choose,fun n=>(h.valid n).meet.choose_spec.1,h.lands.fst_nhds,h.point⟩
namespace Drift
variable (h:Drift p m)
include h
def light:Light:=⟨p,m,h.region,h.vessel.zero,h.vessel.pos,h.vessel.det,fun n=>fit p (h.coeffs n),h.tags,
  tendsto_const_nhds.prodMk_nhds h.coeff,h.tag,h.rad,fun n=>(h.meets n).hit,fun n=>(h.meets n).slope.le⟩
def Pick (x:ℝ):=∃(φ:ℕ→ℕ),StrictMono φ ∧ Tendsto (h.rad∘φ) tail (𝓝 x)
theorem seen (hg:h.Pick x) (hx:Cross p m x):Touch p m x:=by
  obtain ⟨φ,hφ,hr⟩:=hg
  obtain ⟨a,he,hs,_,hv⟩:=Ascend.branch (p:=p) (v:=base p) h.region.bank.ne' h.vessel.pos h.vessel.zero h.vessel.det
  have hu:∀ᶠn in atTop,a (h.coeffs n)=h.tags n:=by
    filter_upwards [(h.coeff.prodMk_nhds h.tag).eventually hv] with n hn
    exact hn (h.meets n).zero
  have hw:Cross p (a (base p)) x:=he.symm ▸ hx
  have hD:AnalyticAt ℝ (gapD p a) (loc p x):=(regular_ray (fit_reg p).contDiffAt.analyticAt hs hw.ray hw.zero).1
  have hz:=hr.prodMk_nhds ((h.coeff.comp hφ.tendsto_atTop).mono_left tail_le)
  have hb:col (gapD p a) Ascend.rad (loc p x)=0:=by
    refine tendsto_nhds_unique ((col_reg hD Ascend.rad).continuousAt.tendsto.comp hz) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hz.eventually hD.eventually_analyticAt,(hφ.tendsto_atTop.eventually hu).filter_mono tail_le] with n hn he
    have hf:=Ascend.radial hn.differentiableAt
    change deriv (δ (fit p (h.coeffs (φ n))).field (a (h.coeffs (φ n)))) (h.rad (φ n))=_ at hf
    rw [he,(h.meets _).slope] at hf
    exact hf
  refine ⟨h.vessel,hx,?_⟩
  rw [←he];exact (Ascend.radial hD.differentiableAt).trans hb
theorem pick:∃x,(x=0∧p.field.trace m=0∨Touch p m x)∧h.Pick x:=by
  obtain ⟨φ,hφ,x,he,hx⟩:=h.light.source_pick h.vessel.span.q
  exact ⟨x,he.imp_right (h.seen ⟨φ,hφ,hx⟩),φ,hφ,hx⟩
theorem low (hg:h.Pick x) (hx:Touch p m x) (hh:∀n,Below (fit p (h.coeffs n)) (h.tags n) (h.rad n)):
    Below p m x:=by
  intro t ht
  obtain ⟨φ,hφ,hr⟩:=hg
  obtain ⟨R,hR,hS⟩:=Duets.longer hx.hit
  have hu:=((hS.part ht.1).near hx.zero).1 _ ⟨le_rfl,(ht.2.trans hR).le⟩
  have hv:=((h.coeff.prodMk_nhds h.tag).comp hφ.tendsto_atTop).mono_left tail_le
  exact le_of_tendsto (hu.tendsto.comp hv) ((hr.eventually_const_lt ht.2).mono fun n hn=>hh _ t ⟨ht.1,hn⟩)
end Drift
end Chambers.Skies.Median.Haven.Holly