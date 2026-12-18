import WheelObstruction261
import Germ261
import WeakGlobal261

/-! A full half-neighborhood of a weak centered field selects
one path component. Selection propagates on any connected
weak locus with the same regular side. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine
variable {f g k : Coeff}

def plus : Set Coeff := {g | vel g 0=0 ∧ 0<tr g 0}
def available (k : Coeff) := ∀ᶠ g in 𝓝 k, g ∈ plus → g ∈ U
def approaches (f k : Coeff) := ∀ᶠ g in 𝓝 k, g ∈ plus → JoinedIn U f g

theorem plus_convex : Convex ℝ plus := by
  intro f hf g hg a b ha hb he
  change vel (a • f+b • g) 0=0 ∧ 0<tr (a • f+b • g) 0
  have hv : vel (a • f+b • g) 0=a • vel f 0+b • vel g 0 := by ext <;> simp [vel,hom]
  have ht : tr (a • f+b • g) 0=a*tr f 0+b*tr g 0 := by simp [tr];ring
  rw [hv,ht,hf.1,hg.1,smul_zero,smul_zero,zero_add]
  refine ⟨rfl,?_⟩
  rcases ha.eq_or_lt with rfl|ha
  · rw [zero_mul,zero_add];exact mul_pos (by linarith only [he]) hg.2
  exact add_pos_of_pos_of_nonneg (mul_pos ha hf.2) (mul_nonneg hb hg.2.le)

theorem plus_frequent (hz : vel k 0=0) (ht : tr k 0=0) : ∃ᶠ g in 𝓝 k, g ∈ plus := by
  apply (Wheel.bias_limit k 1).frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact ⟨by simp [Wheel.bias_vel,hz],by rw [Wheel.bias_tr,ht];simpa using hd⟩

theorem approaches_of_frequent (h : available k) (hf : ∃ᶠ g in 𝓝 k, g ∈ plus ∧ JoinedIn U f g) :
    approaches f k := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨u,⟨hu,hj⟩,hh⟩ := (hf.and_eventually (Metric.ball_mem_nhds k hr)).exists
  have hp := (plus_convex.inter (convex_ball k r)).isPathConnected ⟨u,hu,hh⟩
  filter_upwards [Metric.ball_mem_nhds k hr] with v hv hpos
  exact hj.trans ((hp.joinedIn _ ⟨hu,hh⟩ _ ⟨hpos,hv⟩).mono (fun _ h => hsub h.2 h.1))

theorem available.exists (h : available k) (hz : vel k 0=0) (ht : tr k 0=0) :
    ∃ f, approaches f k := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨u,hu,hh⟩ := ((plus_frequent hz ht).and_eventually (Metric.ball_mem_nhds k hr)).exists
  have hp := (plus_convex.inter (convex_ball k r)).isPathConnected ⟨u,hu,hh⟩
  refine ⟨u,?_⟩
  filter_upwards [Metric.ball_mem_nhds k hr] with v hv hpos
  exact (hp.joinedIn _ ⟨hu,hh⟩ _ ⟨hpos,hv⟩).mono (fun _ h => hsub h.2 h.1)

theorem approaches.unique (h : approaches f k) (h' : approaches g k)
    (hz : vel k 0=0) (ht : tr k 0=0) : JoinedIn U f g := by
  obtain ⟨_,hx,hu,hv⟩ := ((plus_frequent hz ht).and_eventually (h.and h')).exists
  exact (hu hx).trans (hv hx).symm

theorem approaches.prepend (h : approaches g k) (hj : JoinedIn U f g) : approaches f k :=
  h.mono (fun _ hx h' => hj.trans (hx h'))

theorem approaches.near (h : approaches f k) : ∀ᶠ k' in 𝓝 k, approaches f k' :=
  eventually_eventually_nhds.mpr h

theorem approaches.wall (h : approaches f k) {W : Set Coeff} (hW : IsPreconnected W)
    (hh : ∀ g ∈ W, vel g 0=0 ∧ tr g 0=0 ∧ available g)
    (hk : k ∈ W) (hg : g ∈ W) : approaches f g := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hW
  let val := fun x : W => approaches f x
  have he : IsLocallyConstant val := by
    apply (IsLocallyConstant.iff_eventually_eq val).2
    intro x
    obtain ⟨hz,ht,ha⟩ := hh x x.property
    obtain ⟨a,ha⟩ := ha.exists hz ht
    filter_upwards [(continuous_subtype_val.tendsto x).eventually ha.near] with y hy
    obtain ⟨hyz,hyt,_⟩ := hh y y.property
    exact propext ⟨fun h => ha.prepend (h.unique hy hyz hyt),fun h => hy.prepend (h.unique ha hz ht)⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨k,hk⟩ ⟨g,hg⟩).mp h

end Chambers.Hopf
