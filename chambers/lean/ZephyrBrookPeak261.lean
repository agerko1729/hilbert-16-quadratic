import ZephyrBrookTall261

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
variable {c : Params} {z : Plane} 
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

namespace Brook
open Stream.Rill
variable {t:ℝ}
def choose (p:Params) (r:ℝ):=Bank.select (r,(Bank.key p).2)
def ridge (p:Params) (A B:ℝ) (r:ℝ):=Arch.chart (choose p r) A (B*A)
variable {A B:ℝ}
theorem sun_choose (h:High p) (ht:t∈Icc p.q (1/2)):Sun (choose p t)∧0<(choose p t).θ:=by
  apply Bank.valid
  exact ⟨⟨h.left.trans_le ht.1,ht.2.trans_lt (by norm_num)⟩,(Bank.mem h.toSun h.angle).2⟩
theorem choice (h:Sun p):(choose p p.q).C=p.C:=Bank.exactC h
theorem starts (h:Sun p):ridge p A B p.q=Arch.chart p A (B*A):=by
  unfold ridge Arch.chart;rw [choice h];rfl
theorem ridge_reg (h:High p):ContinuousOn (ridge p A B) (Icc p.q (1/2)):=by
  intro u hu;apply ContinuousAt.continuousWithinAt
  have ha:=h.left.trans_le hu.1
  have hb:0<1-u:=by linarith only [hu.2]
  unfold ridge Arch.chart choose Bank.select Bank.G Params.t
  dsimp;fun_prop (disch:=positivity)
theorem bound_reg (h:High p) (hB:0<B):ContinuousOn (fun r=>ChamberWeakBound.ceiling (choose p r) B) (Icc p.q (1/2)):=by
  intro r hr;apply ContinuousAt.continuousWithinAt
  have hp:=sun_choose h hr
  have hq:=h.left.trans_le hr.1
  have hk:0<1-r:=by linarith only [hr.2]
  have ht:0<(choose p r).θ:=hp.2
  have hC:ContinuousAt (fun t=>(choose p t).θ) r:=by
    unfold choose Bank.select Bank.G Params.θ Params.k
    dsimp;fun_prop (disch:=positivity)
  have hh:ContinuousAt (fun t=>ChamberWeakBound.gain (choose p t)) r:=by
    change ContinuousAt (fun t:ℝ=>(1-t)*((1-t)/t)^(-1-t)/(2*(1+t))) r
    have hH:ContinuousAt (fun t:ℝ=>((1-t)/t)^(-1-t)) r:=
      ContinuousAt.rpow (by fun_prop (disch:=positivity)) (by fun_prop) (.inl (by positivity))
    exact ((continuousAt_const.sub continuousAt_id).mul hH).div (by fun_prop) (by positivity)
  have hg:0<ChamberWeakBound.gain (choose p r):=by change 0<(1-r)*((1-r)/r)^(-1-r)/(2*(1+r));positivity
  change ContinuousAt (fun t:ℝ=>max (max 1 (2*((1-t)/t))) (((B/(choose p t).θ)^(1-t)/ChamberWeakBound.gain (choose p t))^t⁻¹)) r
  have hf:ContinuousAt (fun t:ℝ=>(B/(choose p t).θ)^(1-t)) r:=
    (continuousAt_const.div hC ht.ne').rpow (by fun_prop) (.inl (div_pos hB ht).ne')
  have hU:ContinuousAt (fun t:ℝ=>((B/(choose p t).θ)^(1-t)/ChamberWeakBound.gain (choose p t))^t⁻¹) r:=
    (hf.div hh hg.ne').rpow (continuousAt_id.inv₀ hq.ne') (.inl (show (B/(choose p r).θ)^(1-r)/ChamberWeakBound.gain (choose p r)≠0 by positivity))
  fun_prop (disch:=positivity)
structure Strong (p:Params) (A B:ℝ):Prop extends High p where
  after:p.A≤A
  triple:3<A
  ratio:1/p.q<A
  bound:∀u∈Icc p.q (1/2),ChamberWeakBound.ceiling (choose p u) B≤A
  key_le:key p≤B
  price:1/p.q≤B
theorem reserve (h:High p):∃A B,Strong p A B:=by
  let B:=max (key p) (1/p.q)
  have hk:key p≤B:=le_max_left _ _
  obtain ⟨K,hK⟩:=isCompact_Icc.bddAbove_image (bound_reg h (h.posK.trans_le hk))
  let A:=max (max p.A K) (max 3 (1/p.q))+1
  have h₁:max p.A K<A:=(le_max_left _ _).trans_lt (lt_add_one _)
  have h₂:max 3 (1/p.q)<A:=(le_max_right _ _).trans_lt (lt_add_one _)
  exact ⟨A,B,h,(le_max_left _ _).trans h₁.le,(le_max_left _ _).trans_lt h₂,(le_max_right _ _).trans_lt h₂,
    fun u hu=>(hK (mem_image_of_mem _ hu)).trans ((le_max_right _ _).trans h₁.le),hk,le_max_right _ _⟩

end Brook

end Zephyr
end Chambers.Ascend.Dune
