import TestCone261
import WheelObstruction261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m : Plane} {f : Coeff}

def shift (f : Coeff) : Plane := (f 8,f 7)
def unpack (f : Coeff) : Raw :=
  let x := f 8
  let y := f 7
  let q := f 3
  let b := f 4
  let c := f 5
  ⟨q,b,c,f 1-2*q*x-b*y,f 2-b*x-2*c*y,
    q*x^2+b*x*y+c*y^2-f 1*x-f 2*y,-x*y⟩

structure Normal (f : Coeff) : Prop where
  zero : vel f 0=0
  xx : f 9=0
  xy : f 10=1
  yy : f 11=0
  pole : 0<f 7

theorem Normal.push (h : Normal f) : Pushes Id2 (shift f) f (unpack f).make := by
  have ha := congrArg Prod.fst h.zero
  have hb := congrArg Prod.snd h.zero
  simp [vel,hom] at ha hb
  constructor
  · norm_num [Id2,determinant,wedge]
  intro z
  simp only [ext_apply,pairH,act_id]
  ext <;> simp [shift,unpack,Raw.make,hom,h.xx,h.xy,h.yy,ha,hb] <;> ring

theorem Normal.test (h : Normal f) (hh : cone (unpack f)) : Signed (field f) 0 (-1) := by
  let u := h.push.conjugacy
  have he := (h.push.eigenvalues 0).1
  have hc : ContDiff ℝ 3 u.map := by
    change ContDiff ℝ 3 (fun z : Plane => act Id2 z + shift f)
    simp only [act_id]; fun_prop
  have ht : (field (unpack f).make).trace (u.map 0) = u.scale*(field f).trace 0 := by
    rw [field_trace,field_trace]
    change tr _ (act Id2 0+shift f)=1 * _
    simpa using he
  have hz := u.equilibrium ((field_eval _ _).trans h.zero)
  rw [field_eval] at hz
  have hp : 0<(u.map 0).2 := by
    change 0 < (act Id2 0+shift f).2
    simpa [shift,act_id] using h.pole
  have ha := (tested hh hz hp).pull u hc ht
  change Signed (field f) 0 (-1*1) at ha
  rwa [mul_one] at ha

theorem Normal.biased (h : Normal f) (d : ℝ) : Normal (Wheel.bias f d) := by
  refine ⟨by simp [Wheel.bias_vel,h.zero],?_,?_,?_,?_⟩
  all_goals simp [Wheel.bias,h.xx,h.xy,h.yy,h.pole]

theorem continuous_excess (hb : f 4 ≠ 0) : ContinuousAt (fun f => excess (unpack f)) f := by
  have hi (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) f := (continuous_apply i).continuousAt
  have hn : ContinuousAt (fun g => (unpack g).N) f := by simp only [Raw.N,unpack]; fun_prop
  have hd : ContinuousAt (fun g => (unpack g).d) f := by simp only [unpack]; fun_prop
  have he : ContinuousAt (fun g => (unpack g).e) f := by simp only [unpack]; fun_prop
  have hj : ContinuousAt (fun g => (unpack g).j) f := by simp only [unpack]; fun_prop
  have ha : ContinuousAt (fun g => (unpack g).d/g 4) f := hd.div (hi 4) hb
  have hv : ContinuousAt (fun g => distance (unpack g)) f := Real.continuous_sqrt.continuousAt.comp
    ((ha.pow 2).add ((continuousAt_const.mul hn).div ((hi 4).pow 2) (pow_ne_zero 2 hb)))
  have hr : ContinuousAt (fun g => r (unpack g)) f := (hv.sub ha).div_const 2
  have hs : ContinuousAt (fun g => s (unpack g)) f := (hv.add ha).div_const 2
  exact ((continuousAt_const.add (hi 3)).neg.mul (((hi 4).mul hr).pow 2)).add
    (((continuousAt_const.add (continuousAt_const.mul (hi 3))).pow 2).mul
      ((hj.sub (he.mul hs)).sub (((hi 5).mul hs).mul hr)))

theorem persistence (hh : cone (unpack f)) : ∀ᶠ g in 𝓝 f, cone (unpack g) := by
  have hn : Continuous (fun u : Coeff => (unpack u).N) := by simp only [Raw.N,unpack]; fun_prop
  have hd : Continuous (fun u : Coeff => (unpack u).B^2+4*(1-(unpack u).q)*(unpack u).C) := by
    simp only [unpack]; fun_prop
  have hi (i : Fin 12) : ContinuousAt (fun u : Coeff => u i) f := (continuous_apply i).continuousAt
  rcases hh.2 with ⟨hq,hb,ha⟩|⟨hq,hq',ha,hb,he⟩
  · filter_upwards [hn.continuousAt.eventually_const_lt hh.1,(hi 3).eventually_lt_const hq,
      (hi 4).eventually_lt_const hb,hd.continuousAt.eventually_lt_const ha] with u hn hq hb ha
    exact ⟨hn,.inl ⟨hq,hb,ha⟩⟩
  filter_upwards [hn.continuousAt.eventually_const_lt hh.1,(hi 3).eventually_const_lt hq,
    (hi 3).eventually_lt_const hq',(hi 5).eventually_const_lt ha,(hi 4).eventually_const_lt hb,
    (continuous_excess (f:=f) hb.ne').eventually_lt_const he] with u hn hq hq' ha hb he
  exact ⟨hn,.inr ⟨hq,hq',ha,hb,he⟩⟩

theorem Normal.nonneg (h : Normal f) (hh : cone (unpack f))
    (ht : tr f 0=0) (hd : 0<det f 0) : 0≤Hopf.first f 0 := by
  by_contra! he
  have hb := Wheel.weak_birth h.zero ht hd (t:=1) (by simpa using he) (K:=univ) univ_mem
  have ha := (Wheel.bias_limit f 1).eventually (persistence hh)
  obtain ⟨d,⟨⟨G,hg,_⟩,ha⟩,hp⟩ := ((hb.and ha).and self_mem_nhdsWithin).exists
  have hu := (((h.biased _).test ha).2 _ hg.1.1.1 hg.1.2.2).1
  rw [field_trace,Wheel.bias_tr,ht] at hu
  change 0<d at hp
  linarith only [hp,hu]

end Chambers.Tests
