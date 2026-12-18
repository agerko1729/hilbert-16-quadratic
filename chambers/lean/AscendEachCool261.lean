import AscendEachAlarm261

/-! Decreasing the constant coefficient protects both
    mixed comparisons. At matched heat all returns attract. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable
open Bautin (model)
open Bautin.Sky (Flight res)
variable {p r : Params} {x : U} {m : Plane} {t : ℝ}

theorem only (h : Data (2,1) p m) {s t : ℝ} (hs : Cross p m s) (ht : Cross p m t) : s=t := by
  have hg := enclosed_good hs.surrounds hs.zero
  have hN : (p.field.nest m).encard=1 := by rw [←model_field];exact congrArg Prod.snd h.size
  have hi : hits p.field m={t} := by
    symm
    apply (finite_singleton t).eq_of_subset_of_encard_le (singleton_subset_iff.mpr (show t∈hits p.field m from ⟨ht.ray,sub_eq_zero.mpr ht.fix⟩))
    rw [encard_singleton]
    exact (hit_count hg (horiz p) (warm h).ne').trans_eq hN
  have hv : s∈hits p.field m := ⟨hs.ray,sub_eq_zero.mpr hs.fix⟩
  rwa [hi,mem_singleton_iff] at hv

theorem Strong.unfenced (h : Strong p) : ¬Nonempty (Bautin.Sky.Fence p) := by
  obtain ⟨m,hm⟩ := h.data
  obtain ⟨u,hu,r,hr,hd⟩ := h.descends
  have he := hu.unique m hm.high hm.zero
  subst m
  apply hu.no_fence h.pure
  refine ⟨r,hr,fun y _ hy=>?_⟩
  rw [only hm hy hr]
  exact hd.lt_of_ne (regular_cross h.live hr)

theorem retreat (h : Strong p) (hq : p.q=r.q) (hC : p.C=r.C)
    (hA : p.A=r.A) (he : r.e≤p.e) (hj : r.j<p.j) : ¬Nonempty (Flight r) := by
  rintro ⟨u⟩
  apply h.unfenced
  refine ⟨⟨h.toLargerSide,r,hq,hC,u,u.tangent,u.ratioTerm,u.tangent_rate,u.tangent_bound,u.ratio_bound,
    u.end_high,u.ratioTerm_high,?_⟩⟩
  intro y hy
  let m := u.tangent y
  have hv : Flight.run p m y=Flight.run r m y := by simp [Flight.run,Bautin.Sky.dip,Bautin.Sky.off,Bautin.Sky.g,hA,hq]
  have hz : u.ratioTerm y*Flight.run r m y=res r m y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  change u.ratioTerm y*Flight.run p m y<res p m y
  rw [hv,hz]
  unfold res Bautin.Sky.dip Bautin.Sky.off Bautin.Sky.g Params.k
  rw [hA,hq,hC]
  linarith only [hj,mul_le_mul_of_nonneg_right he hy.le]

def Central (p : Params) := p.k≤p.A*(1+p.q) ∧ p.k*p.A≤1+p.q

theorem Central.flip (h : Central p) (w : LargerSide p) : Central p.flipped := by
  change p.k≤1/p.A*(1+p.q) ∧ p.k*(1/p.A)≤1+p.q
  rw [one_div_mul_eq_div,mul_one_div,le_div_iff₀ w.pos,div_le_iff₀ w.pos]
  exact ⟨h.2,h.1.trans_eq (mul_comm _ _)⟩

theorem top_eq (w : LargerSide p) (h : slack p=0) : p.R (-1)=p.R p.A := by
  rw [slack_eq w,Params.α,Params.β,←add_div] at h
  have he := (div_eq_zero_iff.mp h).resolve_right (add_pos zero_lt_one w.pos).ne'
  linarith only [he]

def low (p : Params) (t : ℝ) : Base := (p.A,p.e,p.j-t)
theorem low_heat (p : Params) (t : ℝ) (y : ℝ) : (fit p (low p t)).R y=p.R y-t := by
  simp only [Params.R,Params.xNull,fit,low];ring

theorem Interior.cools (h : Interior x p) (hc : Central p) (hz : slack p=0)
    (ht : t∈Ico 0 (p.R p.A)) : Interior x (fit p (low p t)) := by
  have ha : low p 0∈slice x p := by rw [show low p 0=base p by simp [low,base]];exact h
  have hg : Continuous (low p) := by unfold low;fun_prop
  refine follow ha (fun _ _=>hg.continuousAt) ?_ t ⟨ht.1,le_rfl⟩
  intro u hu hk
  let r := fit p (low p u)
  have hp : 0<r.R r.A := by rw [show r.A=p.A from rfl,low_heat];exact sub_pos.mpr (hu.2.trans_lt ht.2)
  have he : slack r=0 := hz
  have hf : slack r.flipped=0 := by rw [slack_flip hk.side,he,neg_zero,zero_div]
  have hq : 0<r.flipped.R r.flipped.A := by
    rw [flipped_top hk.side,top_eq hk.side he]
    exact div_pos hp (sq_pos_of_pos hk.side.pos)
  apply hk.valid
  · exact ⟨hp,hk.plank.choose_spec.short hc.1,hk.calm (.inl he.le),
      retreat h.1 rfl rfl rfl le_rfl (sub_lt_self _ hu.1)⟩
  exact ⟨hq,hk.flip.plank.choose_spec.short (hc.flip h.1.toLargerSide).1,hk.flip.calm (.inl hf.le),
    retreat h.1.flip rfl rfl rfl le_rfl (div_lt_div_of_pos_right (sub_lt_self _ hu.1) (sq_pos_of_pos h.1.pos))⟩

end Chambers.Ascend.Duets.OneEach