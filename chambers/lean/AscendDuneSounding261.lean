import AscendDuneAnchor261
import AscendDuneSlip261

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

namespace Sail
open Equal (Level Sound)
open Shelf (room grade)
open Bautin.Sky.Press (V)
variable {a r s t:ℝ}
open Bautin.Sky.Press (leaning sun_rate preceding)
open Bautin.Sky.Pull (edited)
variable {i:ℝ}
theorem sails (h:Level c) (hg:Good c) (hi:i^2=1)
    (hr:i*room c c.A<0) (hv:0 < i*(c.q*c.A-c.k)) (ha:r<c.A)
    (hh:∀s∈Ioo r c.A,Moor (chart c s)) : ¬circuit (model c) := by
  intro hn
  rcases hg.toSun.emits hg.pure hn with hs|hs
  all_goals obtain ⟨u⟩ := hs
  swap;exact Wing.impossible u (c.flipped_range h.toSun.range) h.down_miss
  obtain ⟨b,hb,hs⟩:=pushed h hg (right_ne_zero_of_mul hr.ne) hv
  obtain ⟨a,d,M,hd,_,hw⟩:=preceding u h.toSun (hg.rest h.weak).flat hi hb
  have he:∀ᶠt in 𝓝[>] (0:ℝ),time c i t∈Ioo r c.A ∧ 0<time c i t := by
    have hok:0<time c i 0:=by simpa using h.pos
    have hot:r<time c i 0:=by simpa using ha
    have hc:=(timeD c i).continuousAt
    filter_upwards [(hc.eventually_mem (Ioi_mem_nhds hot)).filter_mono nhdsWithin_le_nhds,
      (hc.eventually_mem (Ioi_mem_nhds hok)).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with t ht ht' hh
    refine ⟨⟨ht,?_⟩,ht'⟩
    unfold time
    apply add_lt_of_neg_right
    rw [Shelf.step,←mul_div_assoc,mul_right_comm]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr hh) (add_pos zero_lt_one h.pos)
  have hm:∀ᶠt in 𝓝[>] (0:ℝ),0<t:=eventually_mem_nhdsWithin
  obtain ⟨t,ht,⟨he,hs'⟩,⟨hl,hj⟩,hf⟩:=(hm.and (he.and ((hs d M hd).and
    ((slip h hg u i a).filter_mono nhdsWithin_le_nhds)))).exists
  let w:=chart c (time c i t)
  let W:=edited u.tangent (leaning u a) (i*t)
  have hz:ContinuousAt W (time c i t) :=
    (u.tangent_rate hs').continuousAt.add (continuousAt_const.mul
      (sun_rate u h.toSun (hg.rest h.weak).flat hs' a).continuousAt)
  apply (hh _ he).no_wire h.tie W hz hf
  let J:=fun z:Shelf.Site=>(param z).j+t^2*M
  have hc:ContinuousAt J w:=by
    have hq:0<w.1.1:=h.left
    dsimp [J,Shelf.form];fun_prop (disch:=positivity)
  have hp:= (dip_reg (v:=w) rfl).eventually (hc.eventually_mem (Iio_mem_nhds hj))
  filter_upwards [hp] with x hx hy hu
  exact hw t ht _ hu rfl (add_le_of_nonpos_right hy.le) rfl hl.le hx

theorem safe (h:Level c) (hg:Good (line c a)) (ha:0<a) (hr:r<a)
    (hv:room c a*(c.q*a-c.k)<0) (hh:∀s∈Ioo r a,Moor (chart c s)) :
    ¬circuit (model (line c a)) := by
  have hk:∀s∈Ioo r a,Moor (chart (line c a) s):=by
    intro s hs;rw [again h ha];exact hh s hs
  have hu:=level h ha
  change room (line c a) (line c a).A*((line c a).q*(line c a).A-(line c a).k)<0 at hv
  rcases mul_neg_iff.mp hv with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · apply sails hu hg (i:= -1) (by norm_num) _ _ hr hk
    · simpa only [neg_one_mul] using neg_neg_of_pos h₁
    simpa only [neg_one_mul] using neg_pos.mpr h₂
  apply sails hu hg (i:=1) (by norm_num) _ _ hr hk
  · simpa only [one_mul] using h₁
  simpa only [one_mul] using h₂
end Sail
end Chambers.Ascend.Dune
