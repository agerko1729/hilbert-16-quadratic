import SctLine261

/-! A generic return test suffices for continuation across
    the wall of vanishing mixed coefficient. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (horizontal_tilt Active Related plus_push)
variable {f g k : Coeff}

theorem Traced.horizontal (h : Traced k) (hz : vel k 0=0) (ht : 0≤tr k 0) (he : Face k) :
    ∃ f, ∀ᶠ g in 𝓝 k, g 9=0 → g∈Hopf.plus → g∈U → JoinedIn U f g := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h.and he.near)
  have hn := he.level
  have he := (Wheel.bias_limit k 1).eventually (Metric.ball_mem_nhds k hr)
  simp only [one_mul] at he
  obtain ⟨d,hd,hp⟩ := (eventually_mem_nhdsWithin.and he).exists
  let g := Wheel.bias k d
  have hg : g∈Hopf.plus := by
    refine ⟨by simp [g,Wheel.bias_vel,hz],?_⟩
    rw [show g=Wheel.bias k d from rfl,Wheel.bias_tr];exact add_pos_of_nonneg_of_pos ht (mul_pos two_pos hd)
  have hn' : g 9=0 := by simp [g,Wheel.bias,hn]
  have hc : Tendsto (Wheel.tilt g) (𝓝 0) (𝓝 g) := by
    simpa only [Wheel.tilt_base] using (Wheel.tilt_cont g).tendsto 0
  obtain ⟨v,hv,hh⟩ := ((horizontal_tilt hn' ((hs hp).1 hg).inf).and_eventually
    (hc.eventually (Metric.isOpen_ball.eventually_mem hp))).exists
  have hy : Wheel.tilt g v∈Hopf.plus := ⟨by simp [Wheel.tilt_vel,hg.1],by rw [Wheel.tilt_trace];exact hg.2⟩
  refine ⟨Wheel.tilt g v,?_⟩
  filter_upwards [Metric.ball_mem_nhds k hr] with y h₁ h₂ h₃ h₄
  exact (join_horizontal (convex_ball k r) Metric.isOpen_ball (fun _ h => (hs h).1) (fun _ h => (hs h).2)
    h₁ h₃ h₄ h₂ hh hy (by simp [Wheel.tilt,hn']) hv).symm

theorem Traced.active (h : Traced k) (hz : vel k 0=0) (ht : 0≤tr k 0) : Active k := by
  intro hn
  have hp : ∃ᶠ g in 𝓝 k, g∈Hopf.plus := by
    rcases ht.eq_or_lt with he|ht
    · exact Hopf.plus_frequent hz he.symm
    exact fun hn => hn.self_of_nhds ⟨hz,ht⟩
  obtain ⟨g,hg,hh,hv⟩ := (hp.and_eventually
    (h.and (eventually_eventually_nhds.mpr hn))).exists
  have he := hh hg
  have hc : Continuous (fun k => tr k 0) := by unfold tr;fun_prop
  obtain ⟨y,⟨hu,hz,_⟩,ht,hy⟩ := ((Unfold.centered he.finite he.inf he.nocircuit hg.1 hg.2.ne').and_eventually
    ((hc.continuousAt.eventually_const_lt hg.2).and hv)).exists
  exact hy ⟨⟨hz,ht⟩,hu⟩

theorem Traced.germ (h : Traced k) (hz : vel k 0=0) (ht : 0≤tr k 0) (hi : ¬badInfinity k)
    (hk : Sector k) : ∃ f, Related f k := by
  obtain ⟨g,A,B,H,hA,hp,hg,hH,hs⟩ := hk.align hi
  have h₁ : vel g 0=0 := by simpa [hz,act_zero] using hp.forward 0
  have h₂ : 0≤tr g 0 := by simpa [act_zero] using ht.trans_eq (hp.eigenvalues 0).1.symm
  have hh := h.push hA
  rw [(change_spec A 0 k hA.ne').unique hp] at hh
  obtain ⟨f,hf⟩ := hh.horizontal h₁ h₂ hg
  refine ⟨f,?_⟩
  filter_upwards [hs,hH.eventually hf] with x hs hf hplus hu
  obtain ⟨hd,hp,he⟩ := hs
  exact (hf he.level (plus_push hplus hp) (hp.regular.mpr hu)).trans (hp.joined hd hu).symm

def localClass (k : Coeff) := Active k ∧ ∃ f, Related f k

theorem Traced.localClass (h : Traced k) (hz : vel k 0=0) (ht : 0≤tr k 0)
    (hi : ¬badInfinity k) (hk : Sector k) : localClass k :=
  ⟨h.active hz ht,h.germ hz ht hi hk⟩

theorem wall (h : Related f k) {W : Set Coeff} (hW : IsPreconnected W)
    (hh : ∀ g∈W, localClass g) (hk : k ∈ W) (hg : g ∈ W) : Related f g := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hW
  let val := fun x : W => Related f x
  have he : IsLocallyConstant val := by
    apply (IsLocallyConstant.iff_eventually_eq val).2
    intro x
    obtain ⟨hx,a,ha⟩ := hh x x.property
    filter_upwards [(continuous_subtype_val.tendsto x).eventually ha.near] with y hy
    exact propext ⟨fun h => ha.prepend (h.unique hy (hh y y.property).1),
      fun h => hy.prepend (h.unique ha hx)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨k,hk⟩ ⟨g,hg⟩).mp h

end Chambers.Sct
