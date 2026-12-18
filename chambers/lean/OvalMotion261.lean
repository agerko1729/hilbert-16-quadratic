import OvalRim261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact.Shape
variable {i : Bool} {u v : Shape} {t : ℝ}

def mix (a b t : ℝ) := (1-t)*a+t*b
theorem mix_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) (ht : t∈Icc 0 1) : 0<mix a b t := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · simpa [mix,←h] using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

def slack (u : Shape) (i : Bool) := roof i u.q u.D - u.s
def spare (u : Shape) := u.P-floor u.q u.D u.s
def bend (i : Bool) (u v : Shape) (t : ℝ) : Shape :=
  let q := mix u.q v.q t
  let D := mix u.D v.D t
  let s := roof i q D - mix (u.slack i) (v.slack i) t
  ⟨q,D,s,floor q D s + mix u.spare v.spare t⟩

@[simp] theorem bend_zero : bend i u v 0=u := by simp [bend,mix,slack,spare]
@[simp] theorem bend_one : bend i u v 1=v := by simp [bend,mix,slack,spare]

theorem Rim.bend (hu : Rim i u) (hv : Rim i v) (ht : t∈Icc 0 1) : Rim i (bend i u v t) := by
  constructor
  · exact mix_pos hu.lo hv.lo ht
  · have hh := mix_pos (sub_pos.mpr hu.hi) (sub_pos.mpr hv.hi) ht
    change mix u.q v.q t<1
    unfold mix at hh ⊢;linarith only [hh]
  · exact mix_pos hu.right hv.right ht
  · exact sub_lt_self _ (mix_pos (sub_pos.mpr hu.roof) (sub_pos.mpr hv.roof) ht)
  exact lt_add_of_pos_right _ (mix_pos (sub_pos.mpr hu.floor) (sub_pos.mpr hv.floor) ht)

variable {X : Type*} [TopologicalSpace X] {x : X} {a : X → Shape} {b : X → ℝ}
structure Motion (a : X → Shape) (x : X) : Prop where
  q : ContinuousAt (fun t => (a t).q) x
  D : ContinuousAt (fun t => (a t).D) x
  s : ContinuousAt (fun t => (a t).s) x
  P : ContinuousAt (fun t => (a t).P) x

theorem Rim.motion (hu : Rim i u) (hv : Rim i v) (hb : ContinuousAt b x) (ht : b x∈Icc 0 1) :
    Motion (fun y => Shape.bend i u v (b y)) x := by
  let Q := fun y => mix u.q v.q (b y)
  let D := fun y => mix u.D v.D (b y)
  let S := fun y => Shape.roof i (Q y) (D y)-mix (u.slack i) (v.slack i) (b y)
  have h := hu.bend hv ht
  have hq : 0<Q x := h.lo
  have hk : Q x<1 := h.hi
  have hd : 0<D x := h.right
  have hc : ContinuousAt Q x := by unfold Q mix;fun_prop
  have he : ContinuousAt D x := by unfold D mix;fun_prop
  have hl : ContinuousAt (fun y => limitD i (Q y) (D y)) x := by cases i <;> simp [limitD] <;> fun_prop
  have hs : ContinuousAt S x := by unfold S Shape.roof mix;fun_prop (disch:=positivity)
  refine ⟨hc,he,hs,?_⟩
  change ContinuousAt (fun y => Shape.floor (Q y) (D y) (S y) + mix u.spare v.spare (b y)) x
  unfold Shape.floor door mix
  fun_prop (disch:=positivity)

theorem Motion.rates (h : Motion a x) : ContinuousAt (fun t => (a t).start) x ∧
    ContinuousAt (fun t => (a t).stop) x ∧ ContinuousAt (fun t => (a t).width) x := by
  obtain ⟨hq,hD,hs,hP⟩ := h
  unfold start stop width d
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

theorem Motion.field (h : Motion a x) (hb : ContinuousAt b x) : ContinuousAt (fun t => (a t).F (b t)) x := by
  obtain ⟨hq,hD,hs,hP⟩ := h
  unfold F curve d Offset.Raw.make;fun_prop

end Chambers.Fence.Fact.Shape
