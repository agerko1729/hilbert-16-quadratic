import SkiesRemainder261
import AxisSide261

/-! A monotone potential on the compactified support
of a circuit or periodic orbit must have zero derivative
at each point of that support. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.LineBridge
open Chambers.Affine Wheel Trine
variable {f : Coeff} {q : Space} {p : Plane} {S : Set Space} {z : ℝ→Space} {T:ℝ}
structure Charge (f : Coeff) (S : Set Space) (F D : Space→ℝ) : Prop where
  cont : ∀p∈S,ContinuousAt F p
  rate : ∀(z:ℝ→Space) t,z t∈S→HasDerivAt z (compact f (z t)) t→HasDerivAt (F ∘ z) (D (z t)) t
  sign : ∀p∈S,0≤D p
namespace Charge
variable {F D : Space→ℝ} (h : Charge f S F D)
include h
theorem mono (hz : Trajectory f z) (hs : ∀t,z t∈S) : Monotone (F ∘ z) := by
  have hd t := h.rate z t (hs t) (hz.ode t)
  apply monotone_of_deriv_nonneg (fun t=>(hd t).differentiableAt)
  intro t;rw [(hd t).deriv];exact h.sign _ (hs t)
theorem closed (hz : ClosedOrbit f z T) (hs : ∀t,z t∈S) (x:ℝ) : D (z x)=0 := by
  have hm := h.mono hz.toTrajectory hs
  have he : F ∘ z =ᶠ[𝓝 x] fun _=>F (z x) := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self x hz.pos) (lt_add_of_pos_right x hz.pos)] with y hy
    have hu := hm hy.2.le
    have hv := hm hy.1.le
    have hh := hz.periodic (x-T)
    rw [sub_add_cancel] at hh
    simp only [comp_apply,hz.periodic x,←hh] at hu hv
    exact hu.antisymm hv
  exact (h.rate z x (hs x) (hz.ode x)).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
theorem between {a b : Space} {N:Network f} (he : N.support⊆S) (e : N.Track a b z) (t:ℝ) :
    F a≤F (z t) ∧ F (z t)≤F b := by
  have hm := h.mono e.orbit (fun t=>he (N.track_mem e t))
  exact ⟨le_of_tendsto ((h.cont _ (he (N.knot_mem e.left))).tendsto.comp e.start)
    ((eventually_le_atBot t).mono fun _ ht=>hm ht),
    ge_of_tendsto ((h.cont _ (he (N.knot_mem e.right))).tendsto.comp e.stop)
    ((eventually_ge_atTop t).mono fun _ ht=>hm ht)⟩
theorem network {N:Network f} (he : N.support⊆S) (hq : q∈N.support) : D q=0 := by
  rcases hq with hh|⟨a,b,z,e,x,rfl⟩
  · have hd : HasDerivAt (fun _:ℝ=>q) (compact f q) 0 := by rw [(N.isSaddle hh).2.1];exact hasDerivAt_const _ _
    exact (h.rate _ _ (he (N.knot_mem hh)) hd).unique (hasDerivAt_const _ (F q))
  have hb : F b≤F a := by
    apply N.propagate (P:=fun v=>F b≤F v) _ e.right le_rfl e.left
    intro i j u h' hp
    have hh := h.between he h' 0
    exact hp.trans (hh.1.trans hh.2)
  have hk : F ∘ z=fun _=>F a := by
    funext u
    have hh := h.between he e u
    exact (hh.2.trans hb).antisymm hh.1
  have hv := h.rate z x (he (N.track_mem e x)) (e.orbit.ode x)
  rw [hk] at hv
  exact hv.unique (hasDerivAt_const _ _)
theorem ribbon (hr : Ribbon f p S) (hq : q∈S) : D q=0 := by
  rcases hr with ⟨z,T,hz,_,rfl⟩|⟨N,_,rfl⟩
  · obtain ⟨x,rfl⟩ := hq
    exact h.closed hz mem_range_self x
  exact h.network Subset.rfl hq
end Charge

def upper (S:Set Space) := ∀p∈S,0<p.1.2
theorem witness (hr : Ribbon f (0,1) S) (h : upper S) :
    ∃p∈S,0<p.2∧0<p.1.1∧p.1.2<p.2 := by
  obtain ⟨p,hp,t,ht,he⟩ := hr.ray (show ((1,-1):Plane)≠0 by simp)
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  simp [Sense.vector] at ha hb
  exact ⟨p,hp,by linarith only [hb,ht,h p hp],by linarith only [ha,ht],by linarith only [hb,ht]⟩
end Chambers.Skies.Median.LineBridge