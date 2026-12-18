import OvalMove261
import DuplexParity261
open Set
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Offset (Raw)
variable {f : Coeff} {p : Raw} {m n : Plane}

/-- A clockwise source is on the low side of the direct chart.
    If the offset is negative we reflect and use the high side. -/
theorem Pop.enter (h : Pop f) (he : vel f m=0) (ht : 0<tr f m) (hc : CW f m) :
    ∃ (p : Raw) (r s : Plane), Ends p r s ∧ p.make∈U ∧
      ((JoinedIn U f p.make ∧ 0<tr p.make s ∧ sizes p.make s=sizes f m) ∨
       (JoinedIn U f (reflect p.make) ∧ 0<tr p.make r ∧ sizes p.make r=sizes f m)) := by
  obtain ⟨q,A,t,hq,hA⟩ := align h.regular h.degree
  let a := act A m+t
  have ha : vel q.make a=0 := by unfold a;rw [hq.forward,he,act_zero]
  have hm : 0<tr q.make a := by rw [(hq.eigenvalues m).1];exact ht
  have hj := hq.joined hA h.regular
  obtain ⟨k,z,hk,hu,hz,he,ht,hs⟩ := move_off hj.target_mem ha hm (cw_low (hq.rotation hA hc))
  have hv : sizes k.make z=sizes f m := hs.trans (hq.sizes_eq _).symm
  have hd := hj.trans hu
  have H := h.through hd
  rcases lt_or_gt_of_ne hk with hk|hk
  · let p := reverseY k
    have hh : p.make=reflect k.make := reversed_make k
    have hp : Pop p.make := hh.symm ▸ H.flip
    obtain ⟨r,s,hp'⟩ := hp.ends (neg_pos.mpr hk)
    have h₁ : vel p.make (flipY z)=0 := by
      rw [hh];unfold vel at *;rw [reflect_hom,he,flipY_zero]
    have hr := hp'.upper _ (neg_nonneg.mpr hz.le) h₁
    refine ⟨p,r,s,hp',hp.regular,.inr ⟨?_,?_,?_⟩⟩
    · rwa [hh,reflect_twice]
    · rwa [←hr,hh,reflect_tr]
    rwa [←hr,hh,←sizes_reflect]
  obtain ⟨r,s,hp⟩ := H.ends hk
  have hh := hp.lower z he hz
  exact ⟨k,r,s,hp,H.regular,.inl ⟨hd,hh ▸ ht,hh ▸ hv⟩⟩

theorem Pop.once (h : Pop f) (he : vel f m=0) (ht : 0<tr f m) (hc : CW f m)
    (hn : (sizes f m).2=1) :
    ∃ (p : Raw) (r s : Plane), Ends p r s ∧ p.make∈U ∧ JoinedIn U f (reflect p.make) ∧
      0<tr p.make r ∧ sizes p.make r=sizes f m := by
  obtain ⟨p,r,s,hp,hu,hj|hj⟩ := h.enter he ht hc
  · have hv := Parity.lower hp hu (by rw [hj.2.2,hn])
    exact (hv.not_gt hj.2.1).elim
  exact ⟨p,r,s,hp,hu,hj⟩

theorem Ends.counts (h : Ends p m n) :
    (sizes p.make m).1 = (sizes p.make m).2+(sizes p.make n).2 := by
  let F := field p.make
  have he : F.cycles=F.nest m ∪ F.nest n := by
    ext G
    constructor
    · intro hG
      rcases h.surrounds hG.1 with hh|hh
      · exact .inl ⟨hG,(field_eval _ _).trans h.top,hh⟩
      exact .inr ⟨hG,(field_eval _ _).trans h.bot,hh⟩
    rintro (hp|hp) <;> exact hp.1
  have hd : Disjoint (F.nest m) (F.nest n) := by
    rw [disjoint_left];intro G hG hG'
    have hp := (side hG.1.1 hG.2.2).resolve_right (fun hh => h.high.not_gt hh.1)
    have hn := (side hG.1.1 hG'.2.2).resolve_left (fun hh => h.low.not_gt hh.1)
    obtain ⟨z,hz,_,_,e⟩ := hG.1.1
    have hs : z 0∈G := e ▸ mem_range_self 0
    exact (hp.2 _ hs).not_gt (hn.2 _ hs)
  change F.cycles.encard=_
  rw [he,encard_union_eq hd];rfl

theorem Ends.companion (h : Ends p m n) {a b : ℕ}
    (hm : sizes p.make m=((a:ℕ∞)+(b:ℕ∞),(a:ℕ∞))) :
    sizes p.make n=((a:ℕ∞)+(b:ℕ∞),(b:ℕ∞)) := by
  have hv := h.counts
  rw [hm] at hv
  apply Prod.ext
  · change (sizes p.make m).1=(a:ℕ∞)+b
    rw [hm]
  have ha : (a:ℕ∞)≠⊤ := by simp
  exact le_antisymm ((ENat.add_le_add_iff_left ha).mp hv.ge) ((ENat.add_le_add_iff_left ha).mp hv.le)

end Chambers.Fence
