import AscendBound261
import AscendBox261
import AscendConcave261

/-! Three ordered horizontal returns certify a saturated upper nest.
Their slopes alternate in physical time. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle Restoration Confinement One.Stable
variable {p : Params} {m : Plane} {x : ℝ}

theorem nest_hits (p : Params) (m : Plane) : (p.field.nest m).encard ≤ (hits p.field m).encard := by
  classical
  have hx (G : Orbit) : ∃ x, G∈p.field.nest m → x∈hits p.field m ∧ launch m x∈G := by
    by_cases h : G∈p.field.nest m
    · obtain ⟨⟨hp,_⟩,he,hs⟩ := h
      obtain ⟨y,_,hy,hr⟩ := launches hp hs
      exact ⟨y true,fun _ => ⟨⟨disk_return hp hs he (horiz p) hy (hr true) _ ⟨hy,le_rfl⟩,
         sub_eq_zero.mpr (periodic_fixed hp hs he (horiz p) hy (hr true))⟩,hr true⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose r hr using hx
  apply Set.encard_le_encard_of_injOn (f:=r) (fun G hG => (hr G hG).1)
  intro G hG K hK he
  exact hG.1.1.eq_of_mem hK.1.1 (he ▸ (hr G hG).2) (hr K hK).2

theorem window (h : Cross p m x) (ht : 0<p.field.trace m) {u : ℝ} (hu : 0<u) (hx : u≤x) :
    ∃ L R, 0<L ∧ L<u ∧ x<R ∧ 0<delta p.field m L ∧ delta p.field m R≠0 ∧
      (∀ y∈Ioc 0 R, HasRay p.field m y) := by
  have hg := enclosed_good h.surrounds h.zero
  have hd := disk_return h.periodic h.surrounds h.zero (horiz p) h.ray.pos h.launch_mem
  obtain ⟨L,hL,hl⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y∈Ioo 0 u from Ioo_mem_nhdsGT hu).and
    ((source_sign hg ht).filter_mono nhdsWithin_le_nhds)).exists
  have hv : ∀ᶠ y in 𝓝 x, HasRay p.field m y :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.ray.family h.zero).2
  obtain ⟨r,R,hx',hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  obtain ⟨U,hU,he⟩ := ((show ∀ᶠ y in 𝓝[>] x, y∈Ioo x R from Ioo_mem_nhdsGT hx'.2).and
    ((isolated hg ht.ne' h.ray.pos hd).filter_mono (nhdsGT_le_nhdsNE _))).exists
  refine ⟨L,U,hL.1,hL.2,hU.1,hl (hd L ⟨hL.1,hL.2.le.trans hx⟩),he,?_⟩
  intro y hy
  rcases le_or_gt y x with hh|hh
  · exact hd y ⟨hy.1,hh⟩
  exact hv ⟨hx'.1.trans hh,hy.2.trans_lt hU.2⟩

structure Stack (p : Params) (m : Plane) where
  l : ℝ
  c : ℝ
  r : ℝ
  lc : l<c
  cr : c<r
  low : Cross p m l
  mid : Cross p m c
  high : Cross p m r
  strong : p.field.trace m≠0

theorem stack (hy : 0<m.2) (he : p.field.eval m=0) (ht : p.field.trace m≠0)
    (hn : 3≤(p.field.nest m).encard) : Nonempty (Stack p m) := by
  classical
  have h₃ := hn.trans (nest_hits p m)
  have hz : m∈p.field.marks := by
    change (p.field.nest m).Nonempty
    by_contra! e
    rw [e,encard_empty] at hn
    norm_num at hn
  have hu := hit_count ((disk_marks p.field).subset_good hz) (horiz p) ht
  have hc := le_antisymm (hu.trans ((theorem_1_1 p.field).1 m)) h₃
  obtain ⟨x,y,z,hxy,hxz,hyz,hh⟩ := Set.encard_eq_three.mp hc
  let S : Finset ℝ := {x,y,z}
  have hS : S.card=3 := by simp [S,hxy,hxz,hyz]
  let v := S.orderEmbOfFin hS
  have h (i : Fin 3) : Cross p m (v i) := by
    have he' := S.orderEmbOfFin_mem hS i
    change v i ∈ S at he'
    have hh' : v i∈hits p.field m := by rw [hh];simpa [S] using he'
    exact ⟨he,hy,hh'.1,sub_eq_zero.mp hh'.2⟩
  exact ⟨⟨_,_,_,v.strictMono (by decide),v.strictMono (by decide),h 0,h 1,h 2,ht⟩⟩

namespace Stack
variable (t : Stack p m)
include t
theorem good : m∈p.field.good := enclosed_good t.low.surrounds t.low.zero
theorem card : ({t.l,t.c,t.r} : Set ℝ).encard=3 :=
  Set.encard_eq_three.mpr ⟨_,_,_,t.lc.ne,(t.lc.trans t.cr).ne,t.cr.ne,rfl⟩
theorem subset : {t.l,t.c,t.r}⊆hits p.field m := by
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨⟨t.low.ray,sub_eq_zero.mpr t.low.fix⟩,⟨t.mid.ray,sub_eq_zero.mpr t.mid.fix⟩,
    ⟨t.high.ray,sub_eq_zero.mpr t.high.fix⟩⟩
theorem count : 3≤(p.field.nest m).encard :=
  t.card ▸ (encard_mono t.subset).trans (hit_count t.good (horiz p) t.strong)
theorem all (hx : x∈hits p.field m) : x=t.l ∨ x=t.c ∨ x=t.r := by
  by_contra h
  have hi : x∉({t.l,t.c,t.r}:Set ℝ) := by simpa only [mem_insert_iff,mem_singleton_iff] using h
  have hc := (encard_mono (insert_subset hx t.subset)).trans
    ((hit_count t.good (horiz p) t.strong).trans ((theorem_1_1 p.field).1 m))
  rw [encard_insert_of_notMem hi,t.card] at hc
  norm_num at hc
theorem profile (h : OneSide p) : p.A<m.2 ∧ 0<p.field.trace m ∧ p.α<0 ∧
    ∃ b, Box p b ∧ 0<b.d ∧ One.SourceDomain p b := by
  obtain ⟨_,ha,ht,hα,b,hb,hd,hg⟩ := Ascend.profile h.hp h.contrast t.low.pos t.strong t.count
  exact ⟨ha,ht,hα,b,Box.of_domain hb hd hg,hd,hg⟩
theorem slopes (h : OneSide p) :
    deriv (delta p.field m) t.l<0 ∧ 0<deriv (delta p.field m) t.c ∧ deriv (delta p.field m) t.r<0 := by
  obtain ⟨_,ht,hα,_⟩ := t.profile h
  obtain ⟨L,R,hL,hl,hr,hleft,hright,hret⟩ := window t.high ht t.low.ray.pos (t.lc.trans t.cr).le
  have hu : ∀ x∈Icc L R, HasRay p.field m x := fun x hx => hret x ⟨hL.trans_le hx.1,hx.2⟩
  have hc := annulus h.hp h.left h.right hα h.contrast t.good t.low.pos hu hleft hright
  have a : ZeroAt (delta p.field m) L R t.l := ⟨⟨hl,t.lc.trans (t.cr.trans hr)⟩,sub_eq_zero.mpr t.low.fix⟩
  have b : ZeroAt (delta p.field m) L R t.c := ⟨⟨hl.trans t.lc,t.cr.trans hr⟩,sub_eq_zero.mpr t.mid.fix⟩
  have c : ZeroAt (delta p.field m) L R t.r := ⟨⟨b.1.1.trans t.cr,hr⟩,sub_eq_zero.mpr t.high.fix⟩
  have he : ¬(deriv (delta p.field m) t.l=0 ∨ deriv (delta p.field m) t.c=0 ∨ deriv (delta p.field m) t.r=0) :=
    fun hh => hc (.inr (.inl ⟨t.l,t.c,t.r,t.lc,t.cr,a,b,c,hh⟩))
  push Not at he
  have hf : ∀ x∈Icc L R, AnalyticAt ℝ (delta p.field m) x := fun x hx =>
    ((hu x hx).regular t.low.zero).1.sub analyticAt_id
  have hi {x : ℝ} (hx : x∈Icc L R) (hz : delta p.field m x=0) := t.all ⟨hu x hx,hz⟩
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false hl
    (fun _ hx => hf _ ⟨hx.1,hx.2.trans a.1.2.le⟩) ⟨hleft.le,a.2.le⟩
  have hex : x=t.l := by
    rcases hi ⟨hx.1,hx.2.trans a.1.2.le⟩ hzx with hh|hh|hh <;> linarith [hx.2,t.lc,t.cr]
  subst x
  have ha := lt_of_le_of_ne hdx he.1
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true t.lc
    (fun _ hx => hf _ ⟨hl.le.trans hx.1,hx.2.trans b.1.2.le⟩) ⟨a.2.le,b.2.ge⟩
  have hex : x=t.c := by
    rcases hi ⟨hl.le.trans hx.1,hx.2.trans b.1.2.le⟩ hzx with hh|hh|hh
    · exact (ha.not_ge (hh ▸ hdx)).elim
    · exact hh
    linarith [hx.2,t.cr]
  subst x
  have hb := lt_of_le_of_ne hdx he.2.1.symm
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false t.cr
    (fun _ hx => hf _ ⟨b.1.1.le.trans hx.1,hx.2.trans hr.le⟩) ⟨b.2.ge,c.2.le⟩
  have hex : x=t.r := by
    rcases hi ⟨b.1.1.le.trans hx.1,hx.2.trans hr.le⟩ hzx with hh|hh|hh
    · linarith [hx.1,t.lc]
    · exact (hb.not_ge (hh ▸ hdx)).elim
    exact hh
  subst x
  exact ⟨ha,hb,lt_of_le_of_ne hdx he.2.2⟩

end Stack
end Chambers.Ascend
