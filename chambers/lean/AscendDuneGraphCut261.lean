import AscendDuneGraphLoose261
import AscendDuneNoBreeze261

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
open Duets (Limits Free Stem)
variable {R : ℝ}
namespace Stream.Graph
open Bautin.Sky (Lee off dip res)
variable {t l s:ℝ}
local notation "dip" => Bautin.Sky.dip

variable {a e b s v:ℝ}
theorem bulk (u:Flight c) (h:Wide c) (he:0<e) (ha:0<a) (hv:0<v) (hs:0<s)
    (hB:v*(c.A+(w c)^2)<b) (hh:s*c.k*(1+a/e)^2≤v/2)
    (hg:∀y,0<y→b≤gainAt u a e y) (hu:Sun (slide c (-(1+v)*s))) :
    ∃p:Lee (slide c (-(1+v)*s)),p.tangent=tip u a e s:=by
  have hk:2*(slide c (-(1+v)*s)).k*(Bautin.Sky.slope u.b-s)<1:=by
    have hh:2*c.k*(Bautin.Sky.slope u.b)<1:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
    change 2*c.k*_ <1
    linarith only [hh,mul_pos hs h.toSun.k_pos]
  obtain ⟨hd,ht⟩:=ends a e
  have hp:Tendsto (tip u a e s) atTop (𝓝 (Bautin.Sky.slope u.b-s)):=by
    unfold tip;simpa only [mul_one] using u.end_high.sub (hd.const_mul s)
  have hr:Tendsto (rateTerm u a e s) atTop (𝓝 0):=by
    unfold rateTerm;simpa only [mul_zero,add_zero] using u.ratioTerm_high.add (ht.const_mul s)
  refine ⟨⟨hu,_,hk,tip u a e s,rateTerm u a e s,tip_rate u he,?_,?_,hp,hr,
    fun y hy=>push u h he ha hv hs hB hh hy (hg y hy)⟩,rfl⟩
  · obtain ⟨M,hM,hm⟩:=u.tangent_bound
    refine ⟨M+s*(1+a/e),by positivity,fun y hy=>?_⟩
    obtain ⟨h₁,h₂⟩:=drag_bound ha he hy
    unfold tip
    apply (abs_sub _ _).trans
    rw [abs_of_pos (mul_pos hs h₁)]
    exact add_le_add (hm _ hy) (mul_le_mul_of_nonneg_left h₂ hs.le)
  obtain ⟨M,hM,hm⟩:=u.ratio_bound
  refine ⟨M+s*(a/e),by positivity,fun y hy=>?_⟩
  obtain ⟨h₁,h₂⟩:=turn_bound ha he hy
  unfold rateTerm
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg hs.le h₁)]
  exact add_le_add (hm _ hy) (mul_le_mul_of_nonneg_left h₂ hs.le)

theorem breach (u:Flight c) (h:Wide c) (hf:∀ᶠt in 𝓝[<] (0:ℝ),Land f (slide c t) ∧ 0<(slide c t).θ) : False:=by
  obtain ⟨a,e,b,ha,he,hb,hg⟩:=soften u h
  have hp:=h.pos
  let v:= (b/2)/(c.A+(w c)^2)
  have hv:0<v:=by unfold v;positivity
  have hB:v*(c.A+(w c)^2)<b:=by rw [show v*(c.A+(w c)^2)=b/2 from div_mul_cancel₀ _ (by positivity)];exact half_lt_self hb
  have hc:Tendsto (fun s:ℝ=> -(1+v)*s) (𝓝[>] 0) (𝓝[<] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,eventually_mem_nhdsWithin.mono (fun s hs=>mul_neg_of_neg_of_pos (show -(1+v)<0 by linarith only [hv]) hs)⟩
    have hc:ContinuousAt (fun s:ℝ=> -(1+v)*s) 0:=by fun_prop
    simpa only [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hm:∀ᶠs in 𝓝 (0:ℝ),s*c.k*(1+a/e)^2≤v/2:=by
    have hc:ContinuousAt (fun s:ℝ=>s*c.k*(1+a/e)^2) 0:=by fun_prop
    exact (hc.eventually_mem (Iio_mem_nhds (by simp;positivity))).mono (fun _ h=>h.le)
  have hn:∀ᶠs in 𝓝 (0:ℝ),0<Flight.run c (tip u a e s c.A) c.A :=by
    have hc:ContinuousAt (fun s:ℝ=>Flight.run c (tip u a e s c.A) c.A) 0:=by unfold Flight.run tip;fun_prop
    exact hc.eventually_mem (Ioi_mem_nhds (by simpa only [tip,zero_mul,sub_zero] using u.run_pos hp))
  obtain ⟨s,hs,⟨hz,ht⟩,hm,hn⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),0<s from eventually_mem_nhdsWithin).and
    ((hc.eventually hf).and ((hm.and hn).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w,hw⟩:=bulk u h he ha hv hs hB hm hg hz.toSun
  apply hz.avoids ((Slide.shift ..).1.trans h.pole) ht w
  rw [hw];exact hn
end Stream.Graph

end Chambers.Ascend.Dune
