import CrestResolve261
import SctCutJet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}

theorem weight_reg (f:Coeff) (s:Plane):ContDiff ℝ 1 (weight f s):=by
  unfold weight key mat determinant wedge jac Affine.sq vel hom;fun_prop
theorem solve_diff (hr:∀z:Plane,α<z.2 → ContDiffAt ℝ 2 U z) (hs:α<s.2) (hz:α<z.2)
    (hn:weight f s z≠0):ContDiffAt ℝ 1 (solve f U s) z:=by
  have hw:ContDiffAt ℝ 1 (weight f s) z:=(weight_reg f s).contDiffAt
  have hu:ContDiffAt ℝ 1 U z:=(hr z hz).of_le (by norm_num)
  have hv:=row_diff hr hs hz
  have hj:ContDiffAt ℝ 1 (fun x:Plane=>Jvec (row U s x)) z:=hv.snd.prodMk hv.fst.neg
  have hk:ContDiffAt ℝ 1 (key f s) z:=by unfold key mat determinant wedge jac;fun_prop
  have hm:ContDiffAt ℝ 1 (mat f s) z:=by unfold mat jac;fun_prop
  have ha:ContDiffAt ℝ 1 (fun x:Plane=>act (mat f s x) (Jvec (row U s x))) z:=by
    exact ((hm.fst.fst.mul hj.fst).add (hm.snd.fst.mul hj.snd)).prodMk
      ((hm.fst.snd.mul hj.fst).add (hm.snd.snd.mul hj.snd))
  have hc:ContDiffAt ℝ 1 (fun x:Plane=>Jvec (vel f x)) z:=by unfold Jvec vel hom;fun_prop
  exact (hw.inv hn).smul ((hk.smul ha).add (hu.smul hc))

def Lifts (d:Bend) (f:Coeff) (U:Plane→ℝ) (z:Plane):Prop:=ContDiffAt ℝ 1 d.B z ∧
  (fun x=>wedge (d.B x) (vel f x)) =ᶠ[𝓝 z] U
theorem lift (hf:vel f s=0) (hd:det f s≠0) (he:U s=0) (hs:α<s.2)
    (hc:∀ z:Plane,α<z.2 → ContDiffAt ℝ 2 U z)
    (hG:IsCompact G) (hn:0∉G) (hg:∀z∈G,α<z.2 ∧ (vel f z≠0 ∨ z=s)):
    ∃ d:Bend,∀ z∈G,Lifts d f U z:=by
  have hw (z:Plane) (hz:z∈G):weight f s z≠0:=(active hd (hg _ hz).2).ne'
  have h (z:Plane) (hz:z∈G):ContDiffAt ℝ 1 (solve f U s) z:=solve_diff hc hs (hg _ hz).1 (hw _ hz)
  obtain ⟨W,S,hS,ht⟩:=Sct.Cut.Cover.localize hG hn h
  refine ⟨⟨W,hS.cont,hS.bare,S,hS.compact,hS.outside⟩,?_⟩
  intro x hx
  refine ⟨(h _ hx).congr_of_eventuallyEq (ht x hx),?_⟩
  filter_upwards [ht x hx,(weight_reg f s).continuous.continuousAt.eventually_ne (hw x hx)] with z he' hn
  rw [he'];exact solved hf he hn
end Transfer
end Chambers.Crest