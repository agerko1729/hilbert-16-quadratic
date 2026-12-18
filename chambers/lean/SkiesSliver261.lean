import SkiesBarrier261

/-! Path connectedness near the transverse cut. The small
abscissae have independent ratios to a common width. -/
open Set
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies
variable {w z : Data} {k A B c v t : ℝ}

def sliver (k A B c v : ℝ) : Data :=
  let u := smallWidth A B
  let x : Data := ⟨k,A,B,c*u,v*u,0⟩
  {x with d:=x.bal}
def relC (w : Data) := w.C/w.widthMix
def relV (w : Data) := w.v/w.widthMix
def sliverLine (w z : Data) (t : ℝ) :=
  sliver (hubMix w.k z.k t) (hubMix w.A z.A t) (hubMix w.B z.B t)
    (hubMix w.relC z.relC t) (hubMix w.relV z.relV t)
def EndEast (w : Data) := w.Roots ∧ w.Small ∧ w.U₂ w.v=0

theorem EndsC (h : w.EndEast) : w.relC∈Ioo 0 1 := by
  have ht := width_pos h.1.posB h.1.hA
  exact ⟨div_pos h.1.hC ht,(div_lt_one ht).mpr h.2.1.1⟩
theorem EndsV (h : w.EndEast) : w.relV∈Ioo 0 1 := by
  have ht := width_pos h.1.posB h.1.hA
  exact ⟨div_pos h.1.v ht,(div_lt_one ht).mpr h.2.1.2⟩

theorem sliver_end (hk : 1<k) (ha : B<A) (hb : 0<B) (hc : c∈Ioo 0 1) (hv : v∈Ioo 0 1) :
    (sliver k A B c v).EndEast := by
  let u := smallWidth A B
  have ht : 0<u := width_pos hb ha
  have h₁ : c*u<u := by simpa using mul_lt_mul_of_pos_right hc.2 ht
  have h₂ : v*u<u := by simpa using mul_lt_mul_of_pos_right hv.2 ht
  have he : u≤B := min_le_left _ _
  refine ⟨⟨hk,ha,h₁.trans_le he,mul_pos hc.1 ht,mul_pos hv.1 ht⟩,⟨h₁,h₂⟩,?_⟩
  rw [balance];exact sub_self _

theorem EndEast.id (h : w.EndEast) : sliver w.k w.A w.B w.relC w.relV=w := by
  have hu : w.widthMix≠0 := (width_pos h.1.posB h.1.hA).ne'
  have hc : w.relC*smallWidth w.A w.B=w.C := div_mul_cancel₀ _ hu
  have hv : w.relV*smallWidth w.A w.B=w.v := div_mul_cancel₀ _ hu
  have hh := h.2.2;rw [balance,sub_eq_zero] at hh
  simp only [sliver,hc,hv]
  change {w with d:=w.bal}=w;rw [hh]

theorem sliver_mix {x y : ℝ} (h : x∈Ioo 0 1) (g : y∈Ioo 0 1) (ht : t∈Icc 0 1) :
    hubMix x y t∈Ioo 0 1 := by
  refine ⟨Drift.Good.mix h.1 g.1 ht,?_⟩
  unfold hubMix;linarith only [Drift.Good.mix (sub_pos.mpr h.2) (sub_pos.mpr g.2) ht]

theorem EndEast.join (h : w.EndEast) (g : z.EndEast) : w.DualPath z := by
  have hs (t : ℝ) (ht : t∈Icc 0 1) : (sliverLine w z t).EndEast := by
    refine sliver_end ?_ ?_ (Drift.Good.mix h.1.posB g.1.posB ht)
      (sliver_mix (EndsC h) (EndsC g) ht) (sliver_mix (EndsV h) (EndsV g) ht)
    · unfold hubMix
      linarith only [Drift.Good.mix (sub_pos.mpr h.1.k) (sub_pos.mpr g.1.k) ht]
    unfold hubMix
    linarith only [Drift.Good.mix (sub_pos.mpr h.1.hA) (sub_pos.mpr g.1.hA) ht]
  have hc (t : ℝ) (ht : t∈Icc 0 1) : Smooth (sliverLine w z) t := by
    have ha : 100*hubMix w.A z.A t≠0 := mul_ne_zero (by norm_num) (hs _ ht).1.posA.ne'
    unfold hubMix at ha
    constructor <;> dsimp [sliverLine,sliver,bal,smallWidth,hubMix] <;> fun_prop (disch := assumption)
  have hu (t : ℝ) (ht : t∈Icc 0 1) := (hs _ ht).1.small_wall (hs _ ht).2.1 ((hs _ ht).1.weak_east (hs _ ht).2.2)
  simpa [sliverLine,hubMix,h.id,g.id,DualPath] using arc zero_le_one hc (fun t ht=>(hs _ ht).1) hu

theorem Roots.to_end (h : w.Roots) (ht : w.Small) (he : w.Right) :
    ∃u : Data,u.EndEast ∧ w.DualPath u := by
  let v := w.U₂ w.v
  have hv := (h.right_needs he).2
  have hz : (w.skew v).U₂ (w.skew v).v=0 := by change (w.skew v).U₂ w.v=0;rw [skew_rate];exact sub_self _
  exact ⟨w.skew v,⟨h.turn _,ht,hz⟩,
    h.skew_arc hv (fun x hx=>(h.turn x).small_wall ht (h.skew_right he hx.1 hx.2))⟩

theorem Roots.end_join (h : w.Roots) (g : z.Roots) (hw : w.f∈U) (hz : z.f∈U)
    (hr : w.Right) (hl : ¬w.Left) (hd : w.d<0) (gr : z.Right) (gl : ¬z.Left) (gd : z.d<0) : JoinedIn U w.f z.f := by
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := h.reaches_small hr hl hw hd
  obtain ⟨v,hv,g₁,g₂,g₃⟩ := g.reaches_small gr gl hz gd
  obtain ⟨a,ha,h₄⟩ := hu.to_end h₁ h₂
  obtain ⟨b,hb,g₄⟩ := hv.to_end g₁ g₂
  exact TraceWall.joins (((h₃.trans h₄).trans (ha.join hb)).trans (g₃.trans g₄).symm) hw hz

end Chambers.Trine.Data