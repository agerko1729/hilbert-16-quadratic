import SecSeparate261

/-! A strong center with two strict trapping annuli determines a
single nearby component. This also works when the leading
coefficients are exceptional in the return chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {f g k : Coeff}

theorem Traced.strong_horizontal (h : Traced k) (hz : vel k 0=0) (ht : 0<tr k 0) (hn : k 9=0) :
    ∃ f, ∀ᶠ g in 𝓝 k, g 9=0 → g∈Hopf.plus → g∈U → JoinedIn U f g := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let g := k
  have hp : g∈Metric.ball k r := Metric.mem_ball_self hr
  have hg : g∈Hopf.plus := ⟨hz,ht⟩
  have hn' : g 9=0 := hn
  have hc : Tendsto (Wheel.tilt g) (𝓝 0) (𝓝 g) := by
    simpa only [Wheel.tilt_base] using (Wheel.tilt_cont g).tendsto 0
  obtain ⟨v,hv,hh⟩ := ((horizontal_tilt hn' (hs hp hg).inf).and_eventually
    (hc.eventually (Metric.isOpen_ball.eventually_mem hp))).exists
  have hy : Wheel.tilt g v∈Hopf.plus := ⟨by simp [Wheel.tilt_vel,hg.1],by rw [Wheel.tilt_trace];exact hg.2⟩
  refine ⟨Wheel.tilt g v,?_⟩
  filter_upwards [Metric.ball_mem_nhds k hr] with y h₁ h₂ h₃ h₄
  exact (join_horizontal (convex_ball k r) Metric.isOpen_ball (fun _ h => hs h)
    h₁ h₃ h₄ h₂ hh hy (by simp [Wheel.tilt,hn']) hv).symm

theorem Traced.strong_germ (h : Traced k) (hz : vel k 0=0) (ht : 0<tr k 0) (hi : ¬badInfinity k) :
    ∃ f, Related f k := by
  obtain ⟨p,hp,he⟩ := has_root k
  obtain ⟨r,h₀,hr,hs⟩ := root_branch' (fun hn => hi ⟨_,hp,he,.inr hn⟩) hp he
  let M := fun f => rotate (r f)
  let K := fun f => change (M f) 0 f
  have hd : 0<determinant (M k) := rotate_pos (h₀.trans_ne hp)
  have hp' := change_spec (M k) 0 k hd.ne'
  have hv : vel (K k) 0=0 := by simpa only [hz,act_zero,add_zero] using hp'.forward 0
  have hr' : 0<tr (K k) 0 := by simpa only [act_zero,add_zero] using ht.trans_eq (hp'.eigenvalues 0).1.symm
  have hh : K k 9=0 := rotate_spec (h₀.trans_ne hp) (by rwa [h₀])
  have hM : ContinuousAt M k := by unfold M rotate;fun_prop
  have hK : ContinuousAt K k := change_contAt hM continuousAt_const continuousAt_id hd.ne'
  obtain ⟨f,hf⟩ := (Traced.push h hd).strong_horizontal hv hr' hh
  refine ⟨f,?_⟩
  filter_upwards [hs,hK.eventually hf] with g hs hf hg hu
  have hd : 0<determinant (M g) := rotate_pos hs.1
  have hp := change_spec (M g) 0 g hd.ne'
  exact (hf (rotate_spec hs.1 hs.2) (plus_push hg hp) (hp.regular.mpr hu)).trans
    (Chambers.Affine.joined_change hd 0 hu).symm

theorem Traced.strong_active (h : Traced k) (hz : vel k 0=0) (ht : 0<tr k 0) : Active k := by
  have hh : Tested k := h.self_of_nhds ⟨hz,ht⟩
  have hc : Continuous (fun k => tr k 0) := by unfold tr;fun_prop
  exact ((Unfold.centered hh.finite hh.inf hh.nocircuit hz ht.ne').and_eventually
    (hc.continuousAt.eventually_const_lt ht)).mono fun _ h => ⟨⟨h.1.2.1,h.2⟩,h.1.1⟩

theorem double_germ (h : DoubleTrap k) : ∃ f, Related f k :=
  h.traced.strong_germ h.sole.1 h.trace h.inf

theorem double_active (h : DoubleTrap k) : Active k :=
  h.traced.strong_active h.sole.1 h.trace

theorem Related.strong_wall (h : Related f k) {W : Set Coeff} (hW : IsPreconnected W)
    (hh : ∀ g∈W, vel g 0=0 ∧ 0<tr g 0 ∧ ¬badInfinity g ∧ Traced g)
    (hk : k ∈ W) (hg : g ∈ W) : Related f g := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hW
  let val := fun x : W => Related f x
  have he : IsLocallyConstant val := by
    apply (IsLocallyConstant.iff_eventually_eq val).2
    intro x
    obtain ⟨hz,ht,hi,hx⟩ := hh x x.property
    obtain ⟨a,ha⟩ := hx.strong_germ hz ht hi
    filter_upwards [(continuous_subtype_val.tendsto x).eventually ha.near] with y hy
    obtain ⟨hyz,hyt,_,hy'⟩ := hh y y.property
    exact propext ⟨fun h => ha.prepend (h.unique hy (hy'.strong_active hyz hyt)),
      fun h => hy.prepend (h.unique ha (hx.strong_active hz ht))⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨k,hk⟩ ⟨g,hg⟩).mp h

theorem Related.double_wall (h : Related f k) {W : Set Coeff} (hW : IsPreconnected W)
    (hh : ∀ g∈W, DoubleTrap g) (hk : k∈W) (hg : g∈W) : Related f g :=
  h.strong_wall hW (fun x hx => ⟨(hh x hx).sole.1,(hh x hx).trace,(hh x hx).inf,(hh x hx).traced⟩) hk hg

theorem DoubleTrap.wall {W : Set Coeff} (hW : IsPreconnected W)
    (hh : ∀ g∈W, DoubleTrap g) (hf : f∈U) (hg : g∈U) (hf' : f∈W) (hg' : g∈W) :
    JoinedIn U f g := by
  obtain ⟨k,hk⟩ := double_germ (hh _ hf')
  have h₁ := hk.self_of_nhds ⟨(hh _ hf').sole.1,(hh _ hf').trace⟩ hf
  have h₂ := (hk.double_wall hW hh hf' hg').self_of_nhds ⟨(hh _ hg').sole.1,(hh _ hg').trace⟩ hg
  exact h₁.symm.trans h₂

end Chambers.Node.Elliptic
