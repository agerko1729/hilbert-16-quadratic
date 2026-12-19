import SkiesCoastArrival261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine
open FourCycles Confinement Restoration One.Stable
variable {f:Coeff} {x y:ℝ} {m:Chambers.Plane}
def Twain (f:Coeff) (m:Chambers.Plane):=0<tr f m ∧ ¬neutral f ∧ ((field f).nest m).encard=2
theorem enough_hits (F:Field) (m:Chambers.Plane) (hh:F.T (1,0)=0) : (F.nest m).encard ≤ (Ascend.hits F m).encard := by
  classical
  have hx (G : Orbit) : ∃ x, G∈F.nest m → x∈Ascend.hits F m ∧ launch m x∈G := by
    by_cases h : G∈F.nest m
    · obtain ⟨⟨hp,_⟩,he,hs⟩ := h
      obtain ⟨y,_,hy,hr⟩ := launches hp hs
      exact ⟨y true,fun _ => ⟨⟨disk_return hp hs he hh hy (hr true) _ ⟨hy,le_rfl⟩,
         sub_eq_zero.mpr (periodic_fixed hp hs he hh hy (hr true))⟩,hr true⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose r hr using hx
  apply Set.encard_le_encard_of_injOn (f:=r) (fun G hG => (hr G hG).1)
  intro G hG K hK he
  exact hG.1.1.eq_of_mem hK.1.1 (he ▸ (hr G hG).2) (hr K hK).2


theorem Twain.crosses (h:Twain f m) (hh:(field f).T (1,0)=0):
    ∃G∈(field f).nest m,∃x∈Ascend.hits (field f) m,launch m x∈G ∧
      ∀r∈Ascend.hits (field f) m,x≤r→0<deriv (Confinement.delta (field f) m) r:=by
  have hr:0<(field f).trace m:=h.1.trans_eq (field_trace _ _).symm
  have hg:m∈(field f).good:=(disk_marks _).subset_good (encard_ne_zero.mp (h.2.2.trans_ne (by norm_num)))
  have he: (Ascend.hits (field f) m).encard=2:=
    (le_antisymm (Ascend.hit_count hg hh hr.ne') (enough_hits _ _ hh)).trans h.2.2
  obtain ⟨x,y,hxy,hf⟩:∃x y,x<y ∧ Ascend.hits (field f) m={x,y}:=by
    obtain ⟨x,y,hxy,hf⟩:=encard_eq_two.mp he
    exact hxy.lt_or_gt.elim (fun h=>⟨_,_,h,hf⟩) (fun h=>⟨_,_,h,hf.trans (pair_comm ..)⟩)
  have hx:x∈Ascend.hits (field f) m:=by rw [hf];simp
  have hy:y∈Ascend.hits (field f) m:=by rw [hf];simp
  obtain ⟨G,hm,hG⟩:=hy.1.orbit hg.1 (sub_eq_zero.mp hy.2)
  have hj:launch m y∈G:=(hm.symm ▸ mem_singleton _ : launch m y∈G∩markRay m).1
  have hs:=periodic_inside hG.periodic hg hh hj
  have hd:=disk_return hG.periodic hs hg.1 hh hy.1.pos hj
  obtain ⟨b,hb,hv⟩:=((show ∀ᶠ b in 𝓝[>] (0:ℝ),b∈Ioo 0 x from Ioo_mem_nhdsGT hx.1.pos).and
    ((Confinement.source_sign hg hr).filter_mono nhdsWithin_le_nhds)).exists
  have hi (r:ℝ) (hr:r∈Icc b y):=hd r ⟨hb.1.trans_le hr.1,hr.2⟩
  have hr (r:ℝ) (hr:r∈Icc b y):AnalyticAt ℝ (Confinement.delta (field f) m) r:=
    ((hi r hr).regular hg.1).1.sub analyticAt_id
  obtain ⟨r,ha,he,hk⟩:=find_cross false (f:=Confinement.delta (field f) m) hb.2
    (fun r h=>hr r ⟨h.1,h.2.trans hxy.le⟩) ⟨(hv (hi _ ⟨le_rfl,hb.2.le.trans hxy.le⟩)).le,hx.2.le⟩
  have ho:r∈Ascend.hits (field f) m:=⟨hi r ⟨ha.1,ha.2.trans hxy.le⟩,he⟩
  rw [hf] at ho
  have hz:r=x:=ho.resolve_right (ha.2.trans_lt hxy).ne;subst r
  have hu:=lt_of_le_of_ne hk (simple_hit h.2.1 hg.1 hx)
  obtain ⟨r,ha,he,hk⟩:=find_cross true (f:=Confinement.delta (field f) m) hxy
    (fun r h=>hr r ⟨hb.2.le.trans h.1,h.2⟩) ⟨hx.2.le,hy.2.ge⟩
  have ho:r∈Ascend.hits (field f) m:=⟨hi r ⟨hb.2.le.trans ha.1,ha.2⟩,he⟩
  rw [hf] at ho
  have hz:r=y:=ho.resolve_left (fun he=>hu.not_ge (he ▸ hk))
  subst r
  refine ⟨G,⟨Return.orbit_isolated h.2.1 hG.periodic,hg.1,hs⟩,y,hy,hj,fun r h' hxy'=>?_⟩
  rw [hf] at h'
  have hz:r=y:=h'.resolve_left (hxy.trans_le hxy').ne'
  rw [hz];exact lt_of_le_of_ne hk (simple_hit h.2.1 hg.1 hy).symm

variable {w:Trine.Data} (h:Wind w f)
include h
theorem Wind.twain (hw:w.Roots) (hu:test w<0) (ht:Turns w) (hf:Twain f w.q):¬circuit w.f:=by
  intro hc
  obtain ⟨g⟩:=arc hw hu ht hc
  obtain ⟨G,hG,x,hx,hj,hs⟩:=hf.crosses h.hor
  have hr:=g.inside h hG.1.1 hj hx.1.pos
  have hh (y:ℝ) (hy:y∈Ioc x g.cut):HasRay (field f) w.q y ∧rayReturn (field f) w.q y<g.cut:=by
    obtain ⟨u,hu,hu',he⟩:=g.comes h hG.1.1 hG.2.2 hj hx.1.pos hy.1 hy.2
    obtain ⟨ha,hb⟩:=h.ray hw (hx.1.pos.trans hy.1) hu he
    exact ⟨ha,hb.trans_lt hu'⟩
  have ha (y:ℝ) (hy:y∈Icc x g.cut):HasRay (field f) w.q y:=by
    rcases hy.1.eq_or_lt with rfl|he
    · exact hx.1
    exact (hh _ ⟨he,hy.2⟩).1
  have he:=Excursion.upcross (f:=Confinement.delta (field f) w.q) hr
    (fun t ht=>((ha t ht).regular (h.base hw)).1.differentiableAt.sub differentiableAt_id)
    (fun t ht he=>hs t ⟨ha _ ht,he⟩ ht.1) hx.2.ge
  exact (sub_neg.mpr (hh _ ⟨hr,le_rfl⟩).2).not_ge he.le
end Chambers.Skies.Median.Coast