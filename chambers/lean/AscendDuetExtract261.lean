import AscendDuetBare261

/-! Extraction of the increasing second return from
    two regular orbits about a source. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement Restoration One.Stable
open Bautin (model)
open Fence.Port (Pair)
variable {p : Params} {m : Plane} {x : ℝ}

theorem exhaust (s : Pair p m) (ht : p.field.trace m≠0) (hn : (p.field.nest m).encard≤2) :
    hits p.field m={s.lo,s.hi} := by
  have hh : {s.lo,s.hi}⊆hits p.field m := pair_subset ⟨s.left.ray,sub_eq_zero.mpr s.left.fix⟩
    ⟨s.right.ray,sub_eq_zero.mpr s.right.fix⟩
  symm
  apply (toFinite ({s.lo,s.hi}:Set ℝ)).eq_of_subset_of_encard_le hh
  rw [encard_pair s.lt.ne]
  exact (hit_count (enclosed_good s.left.surrounds s.left.zero) (horiz p) ht).trans hn

theorem regular_cross (hu : model p∈U) (h : Cross p m x) : deriv (D p m) x≠0 := by
  intro he
  rw [D,delta_eq h.ray h.zero] at he
  obtain ⟨G,_,hr⟩ := h.ray.orbit h.zero h.fix
  apply nonneutral hu
  rw [Return.neutral_iff_return,model_field]
  exact ⟨_,_,_,hr,sub_eq_zero.mp he⟩

theorem increasing (s : Pair p m) (ht : 0<p.field.trace m) (hn : (p.field.nest m).encard≤2)
    (hu : model p∈U) : 0<deriv (D p m) s.hi := by
  obtain ⟨L,R,hL,hl,hr,hleft,_,hret⟩ := window s.right ht s.left.ray.pos s.lt.le
  have hv : ∀ x∈Icc L s.hi, HasRay p.field m x := fun x hx => hret x ⟨hL.trans_le hx.1,hx.2.trans hr.le⟩
  have hf : ∀ x∈Icc L s.hi, AnalyticAt ℝ (D p m) x := fun x hx =>
    ((hv x hx).regular s.left.zero).1.sub analyticAt_id
  have ha : D p m s.lo=0 := sub_eq_zero.mpr s.left.fix
  have hb : D p m s.hi=0 := sub_eq_zero.mpr s.right.fix
  have hi {x : ℝ} (hx : x∈Icc L s.hi) (hz : D p m x=0) : x=s.lo ∨ x=s.hi := by
    have hh : x∈hits p.field m := ⟨hv x hx,hz⟩
    rwa [exhaust s ht.ne' hn,mem_insert_iff,mem_singleton_iff] at hh
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false hl (fun _ hx => hf _ ⟨hx.1,hx.2.trans s.lt.le⟩) ⟨hleft.le,ha.le⟩
  have hex : x=s.lo := (hi ⟨hx.1,hx.2.trans s.lt.le⟩ hzx).resolve_right (hx.2.trans_lt s.lt).ne
  subst x
  have h₀ := lt_of_le_of_ne hdx (regular_cross hu s.left)
  obtain ⟨y,hy,hzy,hdy⟩ := find_cross true s.lt (fun _ hy => hf _ ⟨hl.le.trans hy.1,hy.2⟩) ⟨ha.le,hb.ge⟩
  have hey : y=s.hi := (hi ⟨hl.le.trans hy.1,hy.2⟩ hzy).resolve_left (fun e => h₀.not_ge (e ▸ hdy))
  subst y
  exact lt_of_le_of_ne hdy (regular_cross hu s.right).symm

theorem extraction (h : Data (3,2) p m) (ht : 0<p.field.trace m) : ∃c R,Bare p m c R := by
  obtain ⟨b,hb⟩ := h.profile
  obtain ⟨hc,_⟩ := h.source ht hb
  have w := band h.toLargerSide hb (h.bound hb).le
  have hn : (p.field.nest m).encard≤2 := by rw [←model_field];exact (congrArg Prod.snd h.size).le
  obtain ⟨s⟩ := h.pair
  have he := increasing s ht hn h.live
  obtain ⟨L,R,_,_,hr,_,_,hu⟩ := window s.right ht s.left.ray.pos s.lt.le
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos he (sub_eq_zero.mpr s.right.fix)
  obtain ⟨r,hy,hf⟩ := ((show ∀ᶠr in 𝓝[>] s.hi,r∈Ioo s.hi R from Ioo_mem_nhdsGT hr).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s.hi,r,w,hc.beta.le,ht,s.right,he.le,
    fun t hh => hu _ ⟨s.right.ray.pos.trans_le hh.1,hh.2.trans hy.2.le⟩,
    sign_eq_one_iff.mp (hf.trans (sign_pos (sub_pos.mpr hy.1))),?_⟩
  intro t ht'
  have hg : t∈hits p.field m := ⟨ht'.ray,sub_eq_zero.mpr ht'.fix⟩
  rw [exhaust s ht.ne' hn,mem_insert_iff,mem_singleton_iff] at hg
  rcases hg with rfl|rfl
  · exact s.lt.trans hy.1
  exact hy.1

end Chambers.Ascend.Duets
