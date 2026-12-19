import AscendDuneHome261
import AscendDunePrevious261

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

open Bautin.Sky (Canopy)
def dip (v:Shelf.Site) (t:ℝ) := move (Sheet.lift v t) t
theorem dip_reg (hv:v.2.2.2=0) : Tendsto (dip v) (𝓝 (0:ℝ)) (𝓝 v) := by
  have hm:Continuous (dip v):=by unfold dip move Sheet.lift;fun_prop
  have hh:dip v 0=v:=by rw [dip,move_zero,Sheet.lift,←hv]
  simpa [hh] using hm.tendsto 0
theorem dip_mem (ht:(param v).θ=0) {t:ℝ} (hh:t<0) : dip v t∈cell true true := by
  refine ⟨hh,?_⟩
  rw [dip,move_angle,show (param (Sheet.lift v t)).θ=(param v).θ from rfl,ht,zero_add]
  exact hh
theorem tie_freq (hv:v.2.2.2=0) (ht:(param v).θ=0) : ∃ᶠ w in 𝓝 v,w∈cell true true := by
  intro hn
  obtain ⟨t,hh,hn⟩:=((Sheet.sign_freq true).and_eventually ((dip_reg hv).eventually hn)).exists
  exact hn (dip_mem ht hh)
theorem Arrives.close (h:Arrives 1 true true f v) (hs:Moor v) :
    ∀ᶠw in 𝓝 v,w.2.2.2=0 → (param w).θ=0 → Arrives 1 true true f w := by
  filter_upwards [eventually_eventually_nhds.mpr (h.united hs.choose_spec.1.toSun hs.sustains)]
    with w hw hv ht
  exact ((tie_freq hv ht).and_eventually hw).mono fun _ hh=>⟨hh.1,hh.2 hh.1⟩

theorem Moor.no_wire (h:Moor v) (ht:(param v).θ=0) (W:ℝ→ℝ)
    (hc:ContinuousAt W (param v).A) (hg:0<Flight.run (param v) (W (param v).A) (param v).A)
    (hw:∀ᶠt in 𝓝 (0:ℝ), t<0 → LargerSide (param (dip v t)) →
      ∃u:Canopy (param (dip v t)),u.tangent=W) : False := by
  have hh:=h.sustains
  obtain ⟨_,h,hv⟩:=h
  have hr:=h.toGood.sheet hv
  obtain ⟨a,ha,hu,hz,_⟩ := Shelf.branch h.left h.upper h.zero hr.positive
  have hk:(a v).2=(param v).A:=congrArg Prod.snd ha
  have hp:0<(a v).2:=hk.trans_gt h.pos
  have hl:=hu.continuousAt.snd
  rw [←hk] at hc hg
  have he:ContinuousAt (fun y=>Flight.run (param v) (W y) y) (a v).2 := by
    unfold Flight.run;fun_prop
  have hm:=((he.comp (f:=fun w=>(a w).2) hl).eventually_mem (Ioi_mem_nhds hg)).and (hl.eventually_mem (Ioi_mem_nhds hp))
  obtain ⟨t,ho,hw,hh,hz,hy,hk⟩:=((Sheet.sign_freq true).and_eventually
    (hw.and ((dip_reg hv).eventually (hh.and (hz.and hm))))).exists
  have hc:=dip_mem ht ho
  let d:=param (dip v t)
  obtain ⟨m,z,h⟩:=hh hc
  obtain ⟨w,hW⟩:=hw ho (h.toSun.large hc.2)
  have hf:=h.toSun.upper_eq h.pure hk hz h.up h.zero
  dsimp only [Function.comp_apply] at hy
  rw [←hf] at hy
  let H:=h.toSun.well hc.2 h.pure h.up h.zero
  apply no_canopy H h.pure h.rises w
  apply (H.canopy_at w 0).mp
  rw [show launch m 0=m by simp [launch]]
  refine ⟨h.up,?_⟩
  rw [Canopy.span_run,←evalu,h.zero,Prod.snd_zero,sub_zero,hW]
  exact hy
end Chambers.Ascend.Dune
