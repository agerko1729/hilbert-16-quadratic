import AscendTerrace261

/-! Decreasing only the forcing coefficient e protects
both sides of a saturated triple with no second nest. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
variable {p r : Params}

theorem Flight.below (u : Flight r) (hp : Ascend.LargerSide p) (w : Beyond r p) :
    Nonempty (Roof p) := by
  refine ⟨⟨hp,r,w.q.symm,w.C.symm,u,u.tangent,u.ratioTerm,fun {_} h => u.tangent_rate h,
    u.tangent_bound,u.ratio_bound,u.end_high,u.ratioTerm_high,?_⟩⟩
  intro y hy
  have hd := excess_diff w.q.symm w.C.symm (u.tangent y) (u.ratioTerm y) y
  have he : u.ratioTerm y*Flight.run r (u.tangent y) y=res r (u.tangent y) y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  have hg : g p=g r := by simp only [g,w.q,w.A]
  have ho : off p=off r := by simp only [off,w.q,w.A]
  have hl : dip p=dip r := by simp only [dip,hg,w.q]
  rw [he,hg,ho,hl,←w.A] at hd
  simp only [sub_self,zero_mul,mul_zero,add_zero,sub_zero] at hd
  rcases w.either with h|h
  · linarith only [hd,mul_pos (sub_pos.mpr h) hy,w.j]
  linarith only [hd,mul_nonneg (sub_nonneg.mpr w.e) hy.le,h]

end Chambers.Bautin.Sky

namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Beyond Flight)
variable {p : Params} {m : Plane} {v : Base} {E t : ℝ}

def lowerE (v : Base) (t : ℝ) := (v.1,v.2.1-t,v.2.2)
@[simp] theorem lowerE_zero (v : Base) : lowerE v 0=v := by simp [lowerE]
theorem lowerE_cont : Continuous (fun z : Base × ℝ => lowerE z.1 z.2) := by unfold lowerE;fun_prop

theorem lowerE_height (p : Params) (v : Base) (t : ℝ) :
    height p (lowerE v t)=height p v-v.1*t := by unfold lowerE height ceiling;ring

theorem Stack.lowerE_clear (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β)
    (hc : p.field.cycles.encard=3) (ht : 0<t) :
    ¬Nonempty (Flight (fit p (lowerE (base p) t))) ∧
      ¬Nonempty (Flight (fit p (lowerE (base p) t)).flipped) := by
  have he := sub_lt_self p.e ht
  refine ⟨s.recede hp hb ⟨rfl,rfl,rfl,he.le,le_rfl,.inl he⟩,?_⟩
  rintro ⟨u⟩
  exact s.no_back_roof hp hb hc (u.below hp.mirror
    (Beyond.mirror rfl hp.pos rfl rfl he.le le_rfl (.inl he)))

theorem lowerE_follow {T : ℝ} (hp : LargerSide p) (hv : v∈wideEligible p E)
    (hn : (fit p v).field.cycles.encard=3) (he : E≤v.2.1-T)
    (ht : 0<T) (hf : ∀ t∈Ioc 0 T, dips p (lowerE v t)) : lowerE v T∈wideEligible p E := by
  have hbnd {s : ℝ} (hs : s≤T) : E≤(lowerE v s).2.1 := he.trans (sub_le_sub_left hs _)
  let g := lowerE v
  have hg : Continuous g := lowerE_cont.comp (continuous_const.prodMk continuous_id)
  let S := Icc 0 T ∩ g ⁻¹' wideEligible p E
  have hb : closure S⊆Icc 0 T := closure_minimal inter_subset_left isClosed_Icc
  have hc := isCompact_Icc.of_isClosed_subset isClosed_closure hb
  have hs : 0∈S := ⟨⟨le_rfl,ht.le⟩,by simpa [g] using hv⟩
  obtain ⟨b,hb',hm⟩ := hc.exists_isMaxOn ⟨_,subset_closure hs⟩ continuous_id.continuousOn
  obtain ⟨h₀,h₁⟩ := hb hb'
  have hclos : g b∈closure (wideEligible p E) :=
    closure_minimal (show S⊆g ⁻¹' closure (wideEligible p E) from fun _ h => subset_closure h.2) (isClosed_closure.preimage hg) hb'
  have hs' : g b∈wideEligible p E := by
    rcases h₀.eq_or_lt with rfl|h₀
    · exact hs.2
    obtain ⟨m,L,R,hw⟩ := hf b ⟨h₀,h₁⟩
    obtain ⟨hb,w,⟨s⟩⟩ := hv.2.2.2
    obtain ⟨h₃,h₄⟩ := s.lowerE_clear (larger_fit hp (hp.pos.trans_le hv.1)) hb hn h₀
    exact pocket_closed hp hv.1 (hbnd h₁) h₃ h₄ hw hclos
  rcases h₁.eq_or_lt with e|hl
  · exact e ▸ hs'
  have hu : ∀ᶠ t in 𝓝 b, g t∈wideEligible p E := by
    filter_upwards [hg.continuousAt.eventually (wide_open hp hs'),gt_mem_nhds hl] with t ht hh
    exact ht hv.1 (hbnd hh.le)
  obtain ⟨t,ht,hs⟩ := ((show ∀ᶠ t in 𝓝[>] b, t∈Ioo b T from Ioo_mem_nhdsGT hl).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  exact (ht.1.not_ge (hm (subset_closure ⟨⟨h₀.trans ht.1.le,ht.2.le⟩,hs⟩))).elim

end Chambers.Ascend