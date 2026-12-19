import ZephyrLakeDoor261
import ZephyrKeyEnd261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Lake
theorem score_reg (hp:Sun (param v)):ContinuousAt (fun w:Shelf.Site=>Ascend.score (param w)) v:=by
  have ha:0<v.2.1:=hp.pos
  have hq:0<v.1.1:=hp.left
  have hk:0<1-v.1.1:=hp.k_pos
  simp only [Ascend.score,Params.β,Params.R,Params.xNull_eq,Params.θ,Params.k,Params.p,Params.t,Shelf.form]
  fun_prop (disch:=positivity)
theorem miss (h:Air p) (ha:low p p.A) (hv:0≤Ascend.score p):Bautin.Sky.Mismatch p:=by
  have hh:p.p≤p.pStar ∨ p.k≤2/3:=by
    rcases ha with ha|ha
    · right;unfold Params.k;linarith only [ha]
    left
    exact le_of_not_gt fun ht=>ha.not_ge ((Basin.large_A h.pos).mp ht).le
  by_contra hn
  have he:0<Stream.gauge p:=(Stream.Rill.equal_gauge h.toSun h.level.le h.away h.angle hn hh).2
  unfold Stream.gauge at he
  rw [h.level,zero_add] at he
  unfold Ascend.score at hv
  linarith only [he,hv]
theorem seed (h:Air p) (ha:low p p.A) (hv:Ascend.score p=0):Stream.Rill.Seed p:=by
  refine ⟨h.toSun,h.angle,h.level,h.away,hv,?_⟩
  rcases ha with hs|hs
  swap;exact hs
  have hpos:=h.pos
  have hk:=h.k_pos
  have hθ:=h.angle
  have hz:0<p.k*(1+p.A)^2*p.θ:=by positivity
  unfold Ascend.score at hv
  have hn:p.q*p.A-p.k<0:=neg_of_mul_neg_left (by linarith only [hv,hz]) h.away.le
  have ht:p.q*(1+p.A)<1:=by unfold Params.k at hn;linarith only [hn]
  have hu:=mul_lt_mul_of_pos_right (show 1<3*p.q by linarith only [hs]) (add_pos zero_lt_one hpos)
  unfold Focused.strength;linarith only [ht,hu]
end Lake

theorem transport {α:Type*} [TopologicalSpace α] {s:Set α} {t:α→Prop} {u:α}
    (hc:IsPreconnected s) (hu:u∈s) (hm:t u) (hs:∀x∈s,∀ᶠy in 𝓝 x,y∈s→(t y↔t x)):∀x∈s,t x:=by
  classical
  let T: Set α:={x|t x}
  let R:=_root_.interior (sᶜ ∪ T)
  let L:=_root_.interior (sᶜ ∪ Tᶜ)
  have ha {x} (hx:x∈s) (h:t x):x∈R:=by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs x hx] with y hy
    exact if hY:y∈s then .inr ((hy hY).mpr h) else .inl hY
  have hb {x} (hx:x∈s) (h:¬t x):x∈L:=by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs x hx] with y hy
    exact if hY:y∈s then .inr (fun he=>h ((hy hY).mp he)) else .inl hY
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hR,hL⟩:=hc R L isOpen_interior isOpen_interior
    (fun x hx=>if hh:t x then Or.inl (ha hx hh) else Or.inr (hb hx hh)) ⟨_,hu,ha hu hm⟩ ⟨_,hx,hb hx hn⟩
  exact ((interior_subset hL).resolve_left (not_not.mpr hy)) ((interior_subset hR).resolve_left (not_not.mpr hy))

end Zephyr
end Chambers.Ascend.Dune
