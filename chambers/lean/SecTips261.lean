import SecRimEdge261
import SecFaceGap261

/-! Compact paths in the radial-zero slice lift to
paths on the transverse wall by a common small detuning. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Face
open Base
variable {k u r s : ℝ} {f : Coeff} {p q : Plane}

theorem Inside.shrunk (h : Inside k u) (w : (G k u r).Edge) (hs : s∈Ioc (0:ℝ) 1) :
    (G k u (s*r)).Edge := by
  refine ⟨h.shrink w.valid hs,?_,zero h.det.ne' _⟩
  rw [trace,show (1-k)*(s*r)=s*((G k u r).d) by rw [trace];ring]
  exact mul_pos hs.1 w.positive

theorem Inside.lower (h : Inside k u) (w : (G k u r).Edge) (hs : s∈Ioc (0:ℝ) 1) :
    (G k u (s*r)).Holds f ↔ (G k u r).Holds f := by
  let ψ := fun t : ℝ => G k u (t*r)
  have hc : Continuous ψ := by unfold ψ G V;fun_prop
  simpa only [ψ,one_mul] using holds_line (f:=f) isPreconnected_Ioc hc.continuousOn
    (fun t ht => h.shrunk w ht) hs (show 1∈Ioc (0:ℝ) 1 from ⟨one_pos,le_rfl⟩)

def tip (p : Plane) (t : ℝ) := G p.1 p.2 ((1-p.1)*t)
def leads (p : Plane) (f : Coeff) := ∃ t, (tip p t).Edge ∧ (tip p t).Holds f

theorem scale_tip (ht : (tip p s).Edge) : 0<s := by
  have h := ht.positive
  rw [tip,trace,←mul_assoc,←pow_two] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem leads.down (hp : Inside p.1 p.2) (w : (tip p s).Edge)
    (ht : 0<r) (hh : r≤s) : (tip p r).Holds f ↔ (tip p s).Holds f := by
  have hs := scale_tip w
  have he := hp.lower (f:=f) w (show r/s∈Ioc (0:ℝ) 1 from ⟨div_pos ht hs,(div_le_one hs).mpr hh⟩)
  rwa [show r/s*((1-p.1)*s)=(1-p.1)*r by field_simp] at he

theorem leads.holds (h : leads p f) (hp : Inside p.1 p.2) (w : (tip p s).Edge) :
    (tip p s).Holds f := by
  obtain ⟨r,hr,hf⟩ := h
  rcases le_total s r with hh|hh
  · exact (leads.down hp hr (scale_tip w) hh).mpr hf
  exact (leads.down hp w (scale_tip hr) hh).mp hf

theorem tip_cont (h : Inside p.1 p.2) (t : ℝ) :
    ContinuousAt (fun z : ℝ × Plane => tip z.2 z.1) (t,p) := by
  unfold tip
  apply continuousG <;> first | exact h.det | fun_prop

theorem Inside.tips {S : Set Plane} (hc : IsCompact S)
    (h : ∀ p∈S,Inside p.1 p.2 ∧ p.1≠1) : ∃ t, ∀ p∈S, (tip p t).Edge := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ),∀ p∈S,(tip p t).Valid := by
    apply hc.eventually_forall_of_forall_eventually
    intro p hp
    have hu := (h _ hp).1
    have he : (tip p 0).Valid := by simpa [tip] using hu.base
    exact (tip_cont hu 0).eventually he.near
  obtain ⟨t,ht,hh⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (hn.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,fun p hp => ⟨hh _ hp,?_,zero (h _ hp).1.det.ne' _⟩⟩
  rw [tip,trace,←mul_assoc,←pow_two]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (h _ hp).2.symm)) ht

theorem leads.transfer {S : Set Plane} (hp : p∈S) (hq : q∈S) (hc : IsCompact S) (hw : IsPreconnected S)
    (h : ∀ p∈S,Inside p.1 p.2 ∧ p.1≠1) : leads p f ↔ leads q f := by
  obtain ⟨t,hh⟩ := Inside.tips hc h
  have hc' : ContinuousOn (fun p => tip p t) S := fun p hp =>
    ((tip_cont (h p hp).1 t).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hu := holds_line (f:=f) hw hc' hh hp hq
  exact ⟨fun he => ⟨t,hh q hq,hu.mp (he.holds (h p hp).1 (hh _ hp))⟩,
    fun he => ⟨t,hh p hp,hu.mpr (he.holds (h q hq).1 (hh _ hq))⟩⟩

theorem leads.line (F : ℝ → Plane) (hc : Continuous F)
    (h : ∀ t∈Icc (0:ℝ) 1,Inside (F t).1 (F t).2 ∧ (F t).1≠1) :
    leads (F 0) f ↔ leads (F 1) f := by
  let S := F '' Icc (0:ℝ) 1
  have hS : ∀ p∈S, Inside p.1 p.2 ∧ p.1≠1 := by rintro _ ⟨u,hu,rfl⟩;exact h _ hu
  exact leads.transfer (mem_image_of_mem _ (by constructor <;> norm_num))
    (mem_image_of_mem _ (by constructor <;> norm_num)) (isCompact_Icc.image hc)
    (isPreconnected_Icc.image _ hc.continuousOn) hS

end Chambers.SecPair.Face
