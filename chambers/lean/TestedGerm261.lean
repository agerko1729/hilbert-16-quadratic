import TestedChart261

/-! A half-neighborhood with a sufficient return test
selects a unique chamber even at exceptional coefficients.
The exceptional orbits themselves need not be regular. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {f g k : Coeff}

def Related (f k : Coeff) := ∀ᶠ g in 𝓝 k, g∈Hopf.plus → g∈U → JoinedIn U f g
def Active (k : Coeff) := ∃ᶠ g in 𝓝 k, g∈Hopf.plus ∧ g∈U

theorem Traced.active (h : Traced k) (hz : vel k 0=0) (ht : tr k 0=0) : Active k := by
  intro hn
  obtain ⟨g,hg,hh,hv⟩ := ((Hopf.plus_frequent hz ht).and_eventually
    (h.and (eventually_eventually_nhds.mpr hn))).exists
  have he := hh hg
  have hc : Continuous (fun k => tr k 0) := by unfold tr;fun_prop
  obtain ⟨y,⟨hu,hz,_⟩,ht,hy⟩ := ((Unfold.centered he.finite he.inf he.nocircuit hg.1 hg.2.ne').and_eventually
    ((hc.continuousAt.eventually_const_lt hg.2).and hv)).exists
  exact hy ⟨⟨hz,ht⟩,hu⟩

theorem Traced.germ (h : Traced k) (hz : vel k 0=0) (ht : tr k 0=0) (hi : ¬badInfinity k) :
    ∃ f, Related f k := by
  obtain ⟨p,hp,he⟩ := has_root k
  obtain ⟨r,h₀,hr,hs⟩ := root_branch' (fun hn => hi ⟨_,hp,he,.inr hn⟩) hp he
  let M := fun f => rotate (r f)
  let K := fun f => change (M f) 0 f
  have hd : 0<determinant (M k) := rotate_pos (h₀.trans_ne hp)
  have hp' := change_spec (M k) 0 k hd.ne'
  have hv : vel (K k) 0=0 := by simpa only [hz,act_zero,add_zero] using hp'.forward 0
  have hr' : tr (K k) 0=0 := by simpa only [ht,act_zero,add_zero] using (hp'.eigenvalues 0).1
  have hh : K k 9=0 := rotate_spec (h₀.trans_ne hp) (by rwa [h₀])
  have hM : ContinuousAt M k := by unfold M rotate;fun_prop
  have hK : ContinuousAt K k := change_contAt hM continuousAt_const continuousAt_id hd.ne'
  obtain ⟨f,hf⟩ := (Traced.push h hd).horizontal hv hr' hh
  refine ⟨f,?_⟩
  filter_upwards [hs,hK.eventually hf] with g hs hf hg hu
  have hd : 0<determinant (M g) := rotate_pos hs.1
  have hp := change_spec (M g) 0 g hd.ne'
  exact (hf (rotate_spec hs.1 hs.2) (plus_push hg hp) (hp.regular.mpr hu)).trans
    (Chambers.Affine.joined_change hd 0 hu).symm

theorem Related.unique (h : Related f k) (h' : Related g k) (ha : Active k) : JoinedIn U f g := by
  obtain ⟨_,⟨hp,hu⟩,hf,hg⟩ := (ha.and_eventually (h.and h')).exists
  exact (hf hp hu).trans (hg hp hu).symm

theorem Related.prepend (h : Related g k) (hj : JoinedIn U f g) : Related f k :=
  h.mono (fun _ hx h' hu => hj.trans (hx h' hu))

theorem related_of (h : Hopf.approaches f k) : Related f k :=
  h.mono (fun _ hh hp _ => hh hp)

theorem Related.approaches (h : Related f k) (ha : Hopf.available k) : Hopf.approaches f k :=
  (h.and ha).mono (fun _ hh hp => hh.1 hp (hh.2 hp))

theorem Related.near (h : Related f k) : ∀ᶠ k' in 𝓝 k, Related f k' :=
  eventually_eventually_nhds.mpr h

theorem Related.wall (h : Related f k) {W : Set Coeff} (hW : IsPreconnected W)
    (hh : ∀ g∈W, vel g 0=0 ∧ tr g 0=0 ∧ ¬badInfinity g ∧ Traced g)
    (hk : k ∈ W) (hg : g ∈ W) : Related f g := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hW
  let val := fun x : W => Related f x
  have he : IsLocallyConstant val := by
    apply (IsLocallyConstant.iff_eventually_eq val).2
    intro x
    obtain ⟨hz,ht,hi,hx⟩ := hh x x.property
    obtain ⟨a,ha⟩ := hx.germ hz ht hi
    filter_upwards [(continuous_subtype_val.tendsto x).eventually ha.near] with y hy
    obtain ⟨hyz,hyt,_,hy'⟩ := hh y y.property
    exact propext ⟨fun h => ha.prepend (h.unique hy (hy'.active hyz hyt)),
      fun h => hy.prepend (h.unique ha (hx.active hz ht))⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨k,hk⟩ ⟨g,hg⟩).mp h

end Chambers.Node.Elliptic
