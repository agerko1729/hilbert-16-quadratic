import OvalMotion261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact.Shape
variable {i : Bool} {u v : Shape} {b t : ℝ}
def step (u : Shape) (i : Bool) (z : ℝ) := if i then u.edge+z else -z
theorem Rim.begin (h : Rim i u) : u.step i 0=u.edge := by
  cases i
  · simp [step,edge,h.below.le]
  simp [step]

structure Region (i : Bool) (u : Shape) (b : ℝ) : Prop extends u.Strip b where
  alone : u.Alone b
  sign : if i then 0<b else b<0

theorem Region.rim (h : Region i u b) : Rim i u :=
  h.toStrip.rim (fun hi => by subst i;exact le_of_lt h.sign)

theorem Region.reg (h : Region i u b) : u.F b∈U := by
  apply h.toStrip.reg _ h.alone
  cases i
  · exact ne_of_lt h.sign
  exact ne_of_gt h.sign

variable {X : Type*} [TopologicalSpace X] {x : X} {a : X → Shape} {e : X → ℝ}
theorem Motion.step (h : Motion a x) (he : ContinuousAt e x) :
    ContinuousAt (fun t => (a t).step i (e t)) x := by
  cases i
  · exact he.neg
  exact (continuousAt_const.max h.rates.1).add he

theorem Motion.enter (h : Motion a x) (he : ContinuousAt e x) (hz : e x=0) (hr : Rim i (a x)) :
    ∀ᶠ t in 𝓝 x, Rim i (a t) → 0<e t → Region i (a t) ((a t).step i (e t)) := by
  let B := fun t => (a t).step i (e t)
  have hc : ContinuousAt B x := h.step he
  have hb : B x=(a x).edge := by unfold B;rw [hz,hr.begin]
  have hd := h.field hc
  have ht : tr ((a x).F (a x).edge) (a x).N ≠ 0 := by
    rw [F,tn _ _ hr.right.ne']
    exact (div_pos (sub_pos.mpr hr.last) hr.right).ne'
  have H := (hr.base.ends hr.fit).stays_absent ht hr.alone
  have hfits : ∀ᶠ t in 𝓝 x, (B t)^2<(a t).width :=
    (hc.pow 2).eventually_lt h.rates.2.2 (by change (B x)^2 < _;rw [hb];exact hr.fit)
  have hlast := hc.eventually_lt h.rates.2.1 (hb.symm ▸ hr.last)
  have hfirst : ∀ᶠ t in 𝓝 x, 0<e t → (a t).start<B t := by
    cases i
    · have hh : (a x).start<B x := by simp [B,Shape.step,hz,hr.below]
      exact (h.rates.1.eventually_lt hc hh).mono (fun t ht _ => ht)
    exact .of_forall (fun t ht => (le_max_right _ _).trans_lt (lt_add_of_pos_right _ ht))
  rw [←hb] at H
  filter_upwards [hd.tendsto.eventually H,hfits,hlast,hfirst] with t ha hf hl hh hp ht
  have hm : (a t).Strip (B t) := ⟨hp.base,hf,hh ht,hl⟩
  refine ⟨hm,ha _ rfl _ hm.ends.low,?_⟩
  cases i
  · exact neg_neg_of_pos ht
  exact (le_max_left _ _).trans_lt (lt_add_of_pos_right _ ht)

theorem Rim.enter (hr : Rim i u) : ∀ᶠ t in 𝓝[>] (0:ℝ), Region i u (u.step i t) := by
  have h : Motion (fun _ : ℝ => u) 0 := ⟨continuousAt_const,continuousAt_const,continuousAt_const,continuousAt_const⟩
  filter_upwards [(h.enter continuousAt_id rfl hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t ht hp using ht hr hp
end Chambers.Fence.Fact.Shape
