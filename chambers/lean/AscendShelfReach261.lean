import AscendShelfTwin261

/-! Actual chambers over ordinary weak pairs. In a
neighborhood of each such pair every detuning to the
positive-height side belongs to the same chamber. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {x : U} {u v : Site} {E : ℝ}

def nearChamber (x : U) : Set Site :=
  {v | Active v ∧ JoinedIn U x.val (reflect (model (form v)))}
def Touch (x : U) (v : Site) := v∈closure (nearChamber x)
def GoodPair (x : U) (v : Site) := Touch x v ∧ TwinTest (form v)
def elevated : Set Site := {v | 0<v.2.2.2}
def move (v : Site) (t : ℝ) : Site := (v.1,v.2.1,v.2.2.1,t)

theorem shift (v : Site) : Continuous (move v) := by unfold move;fun_prop
@[simp] theorem shift_start (v : Site) : move v v.2.2.2=v := rfl

theorem Active.high (h : Active v) : v∈elevated := by
  obtain ⟨hw,_,_,m,⟨s⟩⟩ := h
  exact (height_form v).symm.trans_gt ((wide_alpha hw).mp (s.larger_source hw).2)

theorem grounded (h : Focused (form v)) : v.2.2.2=0 := by
  rw [←height_form v]
  unfold height base
  rw [h.ceiling_eq,sub_self]

theorem raised_convex : Convex ℝ elevated := by
  intro u hu w hw a b ha hb hab
  change 0<a*u.2.2.2+b*w.2.2.2
  rcases ha.eq_or_lt with ha|ha
  · rw [←ha,zero_mul,zero_add]
    exact mul_pos (by linarith) hw
  exact add_pos_of_pos_of_nonneg (mul_pos ha hu) (mul_nonneg hb hw.le)

theorem rising (h : v.2.2.2=0) : Tendsto (move v) (𝓝[>] 0) (𝓝 v) := by
  have hh := (shift v).tendsto v.2.2.2
  rw [shift_start,h] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem reach_of_near (h : v.2.2.2=0) (hg : ∀ᶠ w in 𝓝 v,w∈elevated → w∈nearChamber x) : Touch x v := by
  apply mem_closure_of_tendsto (rising h)
  filter_upwards [(rising h).eventually hg,eventually_mem_nhdsWithin] with t ht hh
  exact ht hh

theorem GoodPair.above (h : GoodPair x v) : ∀ᶠ w in 𝓝 v,w∈elevated → w∈nearChamber x := by
  obtain ⟨R,hR,hc⟩ := Metric.mem_nhds_iff.mp (collar h.2)
  let S := Metric.ball v R ∩ elevated
  have hs (u : Site) (hu : u∈S) := (hc hu.1).2 hu.2
  obtain ⟨b,hb,hj⟩ := mem_closure_iff_nhds.mp h.1 _ (Metric.ball_mem_nhds _ hR)
  have h₁ : b∈S := ⟨hb,hj.1.high⟩
  let F := fun w => model (form w)
  have hf : ContinuousOn F S := fun u hu => (works (hs u hu).1.left).continuousWithinAt
  have hg := (((convex_ball v R).inter raised_convex).isPathConnected ⟨_,h₁⟩).image' hf
  have hP : F '' S⊆U := image_subset_iff.mpr fun w hw => (hs w hw).2.2.1
  filter_upwards [Metric.ball_mem_nhds _ hR] with w hw h₂
  have hw : w∈S := ⟨hw,h₂⟩
  have hp := (hg.joinedIn _ (mem_image_of_mem _ h₁) _ (mem_image_of_mem _ hw)).mono hP
  exact ⟨hs w hw,hj.2.trans (reflected_path _ hp)⟩

theorem GoodPair.persists (h : GoodPair x v) : ∀ᶠ w in 𝓝 v,w.2.2.2=0 → GoodPair x w := by
  filter_upwards [eventually_eventually_nhds.mpr h.above,collar h.2] with w hw hs ht
  exact ⟨reach_of_near ht hw,hs.1 ht⟩

theorem touch_fit (hj : JoinedIn U x.val (reflect (model p))) (hp : LargerSide p)
    {u : Base} (hc : u∈closure (wideEligible p E)) : Touch x (code (fit p u)) := by
  let f := fun v => code (fit p v)
  have hf : Continuous f := by simp only [f,code,height,base,ceiling,fit,Params.t];fun_prop
  have hu : wideEligible p E⊆ f ⁻¹' closure (nearChamber x) := by
    rintro v ⟨ha,_,hz,hb,m,⟨s⟩⟩
    apply subset_closure
    have hw := larger_fit hp (hp.pos.trans_le ha)
    obtain ⟨b,hB⟩ := s.full_box hw hb
    change Active (f v) ∧ JoinedIn U x.val (reflect (model (form (f v))))
    unfold Active f
    rw [recover]
    exact ⟨⟨hw,hB.beta,hz.target_mem,_,⟨s⟩⟩,hj.trans (reflected_path _ hz)⟩
  exact closure_minimal hu (isClosed_closure.preimage hf) hc

theorem reaches {m : Plane} (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β)
    (hn : (field x).cycles.encard=3) (hj : JoinedIn U x.val (reflect (model p)))
    (ha : ConnectedComponents.mk x∉Bautin.attached) :
    ∃ v, GoodPair x v ∧ ¬obstacle (form v) := by
  obtain ⟨q,hq,hj,ho,E,u,hu⟩ := s.landing hp hb hn hj ha
  refine ⟨code (fit q u),⟨touch_fit hj hq hu.reachable,?_⟩,?_⟩ <;> rw [recover]
  · exact hu.twins hq
  exact ho

end Chambers.Ascend.Shelf