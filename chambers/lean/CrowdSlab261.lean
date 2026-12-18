import CrowdPullGuard261

/-! An open-slab change of coordinates with inward comparison
carries presence to a new source obeying the height criterion. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel Lift Limit
variable {f g : Coeff} {K J : Set Plane} (P : Slab J)

def RegularPull (P : Slab J) (g f : Coeff) (K : Set Plane) :=
  ∀ (x : ℝ→Plane) (v : ℝ→ℝ),Continuous v → (∀t,0<v t) → (∀t,HasDerivAt x (v t • vel f (x t)) t) →
    ∃u : ℝ→Plane,∀t,x t∈P.closed K → HasDerivAt (P.back ∘ x) (u t) t ∧
      ContinuousAt u t ∧ 0≤wedge (vel g (P.back (x t))) (u t)

theorem Slab.forces (h : Guard g K) (hm : ∀p∈rim K,vel g p≠0)
    (hc : closure (inner K)⊆J) (hf : Rotor f) (hfin : (zeros f).Finite)
    (hd : 0<det f 0) (hp : 0<tr f 0) (hw : RegularPull P g f K)
    (he : ∀p∈J,p≠0 → spin f p≤0 → p.2<0 ∧ (vel f p).2≠0) :
    ∃G,(field f).PeriodicOrbit G ∧ G⊆J := by
  have hk : (0:Plane)∈inner K := by intro t _;simpa using h.outside
  have h₀ : (0:Plane)∈J := hc (subset_closure hk)
  obtain ⟨x,hx,hx',hy,hv⟩ := h.launch h.toRotor
  let q := affine (x 0)
  have hq : q∈J := hc (subset_closure hy)
  have hq' : q≠0 := fun hh => spin_move hv (by change vel g q=0;rw [hh,h.base])
  let r := P.send q
  have hr : r∈P.inside K := ⟨P.fw hq,by change P.back (P.send q)∈inner K;rwa [P.left _ hq]⟩
  have hn : r≠0 := by
    intro h'
    apply hq'
    rw [←P.left _ hq,show P.send q=r from rfl,h',←P.base,P.left _ h₀,P.base]
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk r)
  have hz₀ : 0<(z 0).2 := by rw [hz];exact up_pos _
  have hzv : affine (z 0)=r := by rw [hz,affine_up]
  have hmove : Chambers.compact f (z 0)≠0 := by
    intro hu
    have hg := (finite_zero hz₀.ne' hu).2
    rw [hzv] at hg
    exact (he _ hr.1 hn (by simp [spin,hg,wedge])).2 (by simp [hg])
  have ht := hz'.trajectory hmove
  obtain ⟨u,hu⟩ := hw (affine ∘ z) (fun t=>(z t).2) ht.cont.snd (ht.height_pos hz₀)
    (fun t=>ht.affine_rate (ht.height_pos hz₀ t).ne')
  have hinit : (affine ∘ z) 0∈P.inside K := by rwa [comp_apply,hzv]
  have htrap : ∀ᶠ t in atTop,affine (z t)∈P.closed K :=
    (eventually_ge_atTop 0).mono fun t ht' =>
      P.nested (P.stays (x:=affine ∘ z) h hc hm (affine_cont ht hz₀) hinit ht' hu)
  obtain ⟨G,hG,hs⟩ := compact_forces hf hfin hd hp (P.compact h hc)
    (fun p hs=>he p (P.pull hc hs).1) ht hz₀ htrap
  exact ⟨G,hG,fun p hp=>(P.pull hc (hs hp)).1⟩
end Chambers.Fence.Crowd
