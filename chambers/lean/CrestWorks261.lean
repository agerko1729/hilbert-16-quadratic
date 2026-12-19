import CrestFormula261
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
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}

def safe (p:Params) (m s:Plane) (J:ℝ):=∀ x∈track p m s J,p.field.eval (x+m)=0 → x+m=s
theorem shift_det (hm:p.field.eval m=0) (x:Plane):det (central p m) (x-m)=p.field.det x:=by
  have hh:=(translate hm).eigenvalues x
  rw [act_id,←sub_eq_add_neg] at hh
  exact hh.2.trans ((field_det ..).symm)
theorem Formula.works (h:Formula p m s k U b) (hp:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2)
    (hj:0<J) (ht:Tip p s) (hs:m.2<s.2) (hu:safe p m s J):∃d:Bend,d.Test p m s k J:=by
  let T:=track p m s J
  let f:=central p m
  obtain ⟨hc,hx⟩:=clearTrack (J:=J) hp (hy.trans hs) hs
  have hw (x:Plane) (he:x∈T):ContinuousAt (light m s b) x ∧ 0≤light m s b x ∧
      (light m s b x=0 → 0<glow p m s x):=by
    obtain ⟨hz,hb⟩:=hx x he
    exact ⟨h.cont (hy.trans hs) hz,h.bright hy hs hz (hb.elim le_of_lt fun he=>le_of_eq (congrArg Prod.snd he))
      (track_ne hm hj he)⟩
  have gl:Continuous (glow p m s):=gain_cont ..
  obtain ⟨t,_,hh⟩:=boost_positive hc hw gl
  let A:=fun z=>U z+t*note p m s z
  have hz:A (s-m)=0:=by simp [A,h.bottom,note,noise]
  have hr:vel f (s-m)=0:=by rw [←field_eval,centered hm.1];exact ht.2.1
  have hd:det f (s-m)≠0:=(shift_det hm.1 s).trans_ne ht.2.2.ne
  have hn:ContDiff ℝ 2 (note p m s):=noise_reg ..
  have ha:∀ x:Plane, -m.2<x.2 → ContDiffAt ℝ 2 A x:=fun x hx=>
    (h.smooth x (by simp only [Prod.snd_add];linarith only [hx])).add (contDiffAt_const.mul hn.contDiffAt)
  have he:∀ x∈T, -m.2<x.2 ∧ (vel f x≠0 ∨ x=s-m):=by
    intro x hx'
    have hz:0<x.2+m.2:=(hx _ hx').1
    refine ⟨by linarith,?_⟩
    by_cases e:vel f x=0
    · right;apply eq_sub_iff_add_eq.mpr
      apply hu _ hx'
      rw [←centered hm.1,add_sub_cancel_right,field_eval];exact e
    exact .inl e
  have hh': -m.2<(s-m).2:=by change -m.2<s.2-m.2;linarith
  obtain ⟨d,hd⟩:=lift hr hd hz hh' ha hc (fun he=>track_ne hm hj he rfl) he
  refine ⟨d,test_of (P:=fun z=>light m s b z+t*glow p m s z) hm.1 ht.2.1 hd ?_⟩
  intro x he
  refine ⟨hh _ he,(hw _ he).1.add (continuousAt_const.mul gl.continuousAt),?_⟩
  have ha:Continuous (fun z:Plane=>(z+m).2):=by fun_prop
  exact (ha.continuousAt.eventually_const_lt (hx _ he).1).mono (fun _ hz=>h.bill hz t)
end Transfer
end Chambers.Crest