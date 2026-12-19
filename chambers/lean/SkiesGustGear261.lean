import SkiesGustFlow261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
def face (e:Bool) (q:Plane):=if e then q else flipY q
def flag (e:Bool) (f:Coeff):=if e then f else Sct.reverse f
theorem both (e:Bool) (q:Plane):face e (face e q)=q:=by cases e <;>simp [face,flipY_twice]
theorem zero (e:Bool):face e 0=0:=by cases e <;>simp [face,flipY_zero]
theorem smooth (e:Bool):Continuous (face e):=by
  cases e
  · change Continuous flipY; unfold flipY;fun_prop
  exact continuous_id
def rad (e:Bool) (C:ℝ):=ZU C ∘ face e
def zone (e:Bool) (C:ℝ) (x:Box):Set Plane:={q|0<1+C*(face e q).2 ∧ (rad e C q).1<b x}
def warp (C:ℝ) (x y:Box) (q:Plane):=xy C (Z C q) (Wave.speed C q/J x y (Z C q))
def out (e:Bool) (C:ℝ) (x y:Box):=warp C x y ∘ face e
def inside (e:Bool) (C:ℝ) (x y:Box) (q:Plane):=face e (xy C (Z C q) (J x y (Z C q)*Wave.speed C q))
variable {e:Bool} {q:Plane} {P:ℝ→Space} {f:Coeff} {a:ℝ}
theorem open_zone (e:Bool) (C:ℝ) (x:Box):IsOpen (zone e C x):=by
  cases e
  · exact wall_open _ _
  exact Echo.wall_open _ _
theorem middle (hx:Base p x):0∈zone e C x:=by
  cases e
  · exact wall0 hx.gap
  exact Echo.wall0 hx.gap
theorem still (C:ℝ) (x y:Box) (e:Bool):out e C x y 0=0:=by
  rw [out,comp_apply,zero];simp [warp,xy,Z,Wave.speed]
theorem gate (hc:0<C) (hy:Base p y) (hq:q∈zone e C y) (hm:q≠0)
    (hs:spin (flag e (g p C y s)) q≤0):q.2≠0∧(vel (flag e (g p C y s)) q).2≠0:=by
  cases e
  · exact Wave.gate hc hy hq.1 hq.2 hm hs
  exact Echo.gate hc hy hq.1 hq.2 hm hs
theorem walkD (h:Trajectory (flag e f) P) (ht:0<(P a).2):HasDerivAt (face e ∘ affine ∘ P)
    ((dir e*(P a).2) • vel f (face e (affine (P a)))) a:=by
  cases e
  · rw [show dir false= -1 from rfl,neg_one_mul];exact down h ht
  rw [show dir true=1 from rfl,one_mul];exact h.affine_rate ht.ne'
namespace Twin
variable (v:Twin p x y)
include v
theorem cont_in (hc:0<C) (hz:0<1+C*q.2):ContinuousAt (inside e C x y) q:=by
  have hp:=xpos hz
  have ht: -1≤Z C q:=by linarith only [hp]
  have hf:ContinuousAt (J x y) (Z C q):=(v.deriv ht).continuousAt
  have hu:ContinuousAt (Wave.speed C) q:=(wall hz).snd
  have hw:ContinuousAt (Z C) q:=(wall hz).fst
  have hh:=smooth e
  unfold inside xy;fun_prop (disch:=positivity)
theorem cont_out (hc:0<C) (hz:0<1+C*(face e q).2):ContinuousAt (out e C x y) q:=by
  have hp:=xpos hz
  have ht: -1≤Z C (face e q):=by linarith only [hp]
  have hf:ContinuousAt (J x y) (Z C (face e q)):=(v.deriv ht).continuousAt
  have hu:ContinuousAt (Wave.speed C) (face e q):=(wall hz).snd
  have hw:ContinuousAt (Z C) (face e q):=(wall hz).fst
  have hj:=v.pos ht
  apply ContinuousAt.comp _ (smooth e).continuousAt
  unfold warp xy;fun_prop (disch:=positivity)
theorem undo (hc:0<C) (hz:0<1+C*(face e q).2):inside e C x y (out e C x y q)=q:=by
  have hp:=xpos hz
  have ht: -1≤Z C (face e q):=by linarith only [hp]
  unfold inside out warp;rw [comp_apply,encodeZ hc hp,encodeU hc hp,mul_div_cancel₀ _ (v.pos ht).ne',decode hc hz,both]
theorem fits (hc:0<C) (hz:0<1+C*q.2) (hb:Z C q<b x):inside e C x y q∈zone e C y:=by
  have hp:=xpos hz
  change 0<1+C*(face e (inside e C x y q)).2 ∧ Z C (face e (inside e C x y q))<b y
  rw [inside,both,ypos hc hp,encodeZ hc hp,←v.floor]
  exact ⟨one_div_pos.mpr hp,hb⟩
end Twin
end Chambers.Skies.Median.Coast.Wave.Tide