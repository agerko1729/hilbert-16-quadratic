import Spin261
import QuietTracks261

/-! Time spent in a focal neighborhood forces five alternating
sections. Long cycles and circuit arcs cannot make these visits. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Angle
open FourCycles (wedge)
open Local (square)
open Chambers.Oscillation (test crosses)

variable {f : Coeff} {p : Space} {x : ℝ → Space}

theorem signed (v m : Plane) (q : Space) (hw : 0 < q.2) :
    test v (wedge v m) q = wedge v (affine q - m) * q.2 := by
  simp only [test,wedge,affine,Prod.fst_sub,Prod.snd_sub]
  field_simp
  ring

def visits (v : Plane) (x : ℝ → Space) (K : ℝ) : Prop :=
  ∃ k a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e-b < K ∧
    0 < test v k (x a) ∧ crosses (test v k ∘ x) b c d e

theorem focus.visits (h : focus f p) :
    ∃ K > (0:ℝ), ∃ S ∈ 𝓝 p, ∀ᶠ g in 𝓝 f, ∀ (z : ℝ → Space) (b : ℝ),
      Trajectory g z → (∀ t ∈ Icc b (b+K), z t ∈ S) → ∀ v, v ≠ 0 → Angle.visits v z K := by
  obtain ⟨C,m,N,S,hC,hN,hS,he⟩ := h.near
  let L := Real.pi / C + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨5*L,by positivity,S,hS,?_⟩
  filter_upwards [hN] with g hg z b hz hzs v hv
  let k := wedge v (m g)
  have step (a : ℝ) (ha : b ≤ a) (ha' : a+L ≤ b+5*L) :
      (∃ t ∈ Ioo a (a+L), 0 < test v k (z t)) ∧ ∃ t ∈ Ioo a (a+L), test v k (z t) < 0 := by
    have hh (t : ℝ) (ht : t ∈ Ioo a (a+L)) := he g hg (z t)
      (hzs t ⟨ha.trans ht.1.le,ht.2.le.trans ha'⟩)
    obtain ⟨⟨s,hs,hs'⟩,⟨t,ht,ht'⟩⟩ := hits (z:=fun t => affine (z t) - m g)
      (D:=fun t => (z t).2 • vel g (affine (z t))) hv hC
      (show Real.pi / C < a+L-a by unfold L; linarith)
      (fun t ht => (hz.affine_rate (hh t ht).1.ne').sub_const (m g))
      (fun t ht => ((hh t ht).2.2 (hz.affine_moving (hh t ht).1.ne')).le)
    refine ⟨⟨s,hs,?_⟩,⟨t,ht,?_⟩⟩
    · rw [show k = wedge v (m g) from rfl, signed v _ _ (hh s hs).1]
      exact mul_pos hs' (hh s hs).1
    · rw [show k = wedge v (m g) from rfl, signed v _ _ (hh t ht).1]
      exact mul_neg_of_neg_of_pos ht' (hh t ht).1
  obtain ⟨t₀,h₀,h₀'⟩ := (step b le_rfl (by linarith)).1
  obtain ⟨t₁,h₁,h₁'⟩ := (step (b+L) (by linarith) (by linarith)).2
  obtain ⟨t₂,h₂,h₂'⟩ := (step (b+2*L) (by linarith) (by linarith)).1
  obtain ⟨t₃,h₃,h₃'⟩ := (step (b+3*L) (by linarith) (by linarith)).2
  obtain ⟨t₄,h₄,h₄'⟩ := (step (b+4*L) (by linarith) (by linarith)).1
  exact ⟨k,t₀,t₁,t₂,t₃,t₄,h₀.2.trans h₁.1,by linarith [h₁.2,h₂.1],by linarith [h₂.2,h₃.1],
    by linarith [h₃.2,h₄.1],by linarith [h₄.2,h₁.1],h₀',h₁',h₂',h₃',h₄'⟩

def Sparse (K : ℝ) (x : ℝ → Space) : Prop := ∃ v, v ≠ 0 ∧ ¬ visits v x K

theorem sparse_long {K T : ℝ} (hz : ClosedOrbit f x T) (ht : K ≤ T) : Sparse K x := by
  obtain ⟨v,hv,ha⟩ := Limit.unit_root f
  have hn : v ≠ 0 := by rintro rfl; simp at hv
  refine ⟨v,hn,?_⟩
  rintro ⟨k,a,b,c,d,e,_,h₁,h₂,h₃,h₄,_,he⟩
  exact Oscillation.excludes hz hn ha k h₁ h₂ h₃ (h₄.trans_le ht) he

theorem sparse_track (h : Limit.connection f x) (K : ℝ) : Sparse K x := by
  obtain ⟨v,hv,ha⟩ := Limit.unit_root f
  have hn : v ≠ 0 := by rintro rfl; simp at hv
  refine ⟨v,hn,?_⟩
  obtain ⟨N,A,C,h⟩ := h
  rintro ⟨k,a,b,c,d,e,h₁,h₂,h₃,h₄,_,he,he'⟩
  exact Limit.quiet_track hn ha h k a b c d e h₁ h₂ h₃ h₄ he he'

variable {ι : Type*} {l : Ultrafilter ι} {F : ι → Coeff} {z : ι → ℝ → Space}

theorem within_limit (hf : Tendsto F l (𝓝 f)) (hz : ∀ᶠ n in (l:Filter ι), Solution (F n) (z n))
    (hx : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t)))
    {D : Set ℝ} (hd : IsCompact D) {S : Set Space} (hs : ∀ t ∈ D, S ∈ 𝓝 (x t)) :
    ∀ᶠ n in (l:Filter ι), ∀ t ∈ D, z n t ∈ S := by
  by_contra hn
  have hb := Ultrafilter.eventually_not.mpr hn
  push Not at hb
  obtain ⟨b,hb⟩ := hb.choice
  obtain ⟨t,ht,ht'⟩ := hd.ultrafilter_le_nhds' (l.map b) (hb.mono fun _ h => h.1)
  have hc := Solution.moving_time hz hf (show Tendsto b l (𝓝 t) from ht') (hx t)
  obtain ⟨n,hn,he⟩ := (hb.and (hc.eventually (hs t ht))).exists
  exact hn.2 he

theorem no_focal_end (hf : Tendsto F l (𝓝 f))
    (hz : ∀ᶠ n in (l:Filter ι), Trajectory (F n) (z n))
    (hx : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t)))
    (hsp : ∀ K, ∀ᶠ n in (l:Filter ι), Sparse K (z n))
    (hp : Tendsto x atTop (𝓝 p)) : ¬ focus f p := by
  intro ha
  obtain ⟨K,_,S,hS,he⟩ := ha.visits
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hp.eventually (interior_mem_nhds.mpr hS))
  have hm := within_limit hf (hz.mono fun _ h => h.solution) hx
    (isCompact_Icc (a:=b) (b:=b+K)) (fun t ht => mem_interior_iff_mem_nhds.mp (hb t ht.1))
  obtain ⟨n,hn,hh,h₁,v,hv,hv'⟩ := (hz.and ((hf.eventually he).and (hm.and (hsp K)))).exists
  exact hv' (hh _ _ hn h₁ v hv)

end Chambers.Angle
