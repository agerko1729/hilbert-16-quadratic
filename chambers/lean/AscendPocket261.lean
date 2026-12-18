import AscendUpperCase261

/-! An interior dip and a positive later displacement.
On a saturated stack both tests precede the outer root. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Confinement
variable {p : Params} {m : Plane} {L R : ℝ}

structure Pocket (p : Params) (m : Plane) (L R : ℝ) : Prop where
  he : p.field.eval m=0
  hy : 0<m.2
  ht : 0<p.field.trace m
  lt : L<R
  ret : ∀ t∈Icc L R, HasRay p.field m t
  neg : Confinement.delta p.field m L<0
  pos : 0<Confinement.delta p.field m R

namespace Pocket
variable (s : Pocket p m L R)
include s

theorem roots : ∃ l c, l<c ∧ L<c ∧ c<R ∧ Cross p m l ∧ Cross p m c := by
  let D := Confinement.delta p.field m
  obtain ⟨u,hu,hu',_⟩ := find_cross true (f:=D) s.lt
    (fun r h => ((s.ret r h).regular s.he).1.sub analyticAt_id) ⟨s.neg.le,s.pos.le⟩
  have hl : L<u := lt_of_le_of_ne hu.1 (fun hh => s.neg.ne (hh.symm ▸ hu'))
  have hu₀ : u<R := lt_of_le_of_ne hu.2 (fun hh => s.pos.ne' (hh ▸ hu'))
  have H : Cross p m u := ⟨s.he,s.hy,s.ret _ hu,sub_eq_zero.mp hu'⟩
  obtain ⟨l,r,h₀,hL,hr',hh,_,hf⟩ := window H s.ht (s.ret L ⟨le_rfl,s.lt.le⟩).pos hu.1
  have hs (t : ℝ) (hs : t∈Icc l L) := hf t ⟨h₀.trans_le hs.1,hs.2.trans (hu.1.trans hr'.le)⟩
  obtain ⟨y,hy',hz,_⟩ := find_cross false (f:=D) hL
    (fun _ hx => ((hs _ hx).regular s.he).1.sub analyticAt_id) ⟨hh.le,s.neg.le⟩
  exact ⟨y,u,hy'.2.trans_lt hl,hl,hu₀,⟨s.he,s.hy,hs y hy',sub_eq_zero.mp hz⟩,H⟩

theorem high (t : Stack p m) (hp : LargerSide p) (hb : 0≤p.β) : R<t.r := by
  obtain ⟨_,x,_,hx,_,_,hc⟩ := s.roots
  have he : L<t.r := by
    rcases t.all ⟨hc.ray,sub_eq_zero.mpr hc.fix⟩ with hh|hh|hh <;> linarith only [hh,hx,t.lc,t.cr]
  rcases lt_trichotomy R t.r with hv|rfl|hv
  · exact hv
  · exact (s.pos.ne' (sub_eq_zero.mpr t.high.fix)).elim
  exact (s.pos.not_ge (t.larger_outside hp hb hv (fun y h => s.ret y ⟨he.le.trans h.1,h.2⟩)).le).elim

theorem saturates {r : ℝ} (hr : R≤r) (hc : Cross p m r) : Nonempty (Stack p m) := by
  obtain ⟨l,c,h₁,_,h₂,h₃,h₄⟩ := s.roots
  exact ⟨⟨l,c,r,h₁,h₂.trans_le hr,h₃,h₄,hc,s.ht.ne'⟩⟩

theorem keep (hp : LargerSide p) :
    ∀ᶠ v in 𝓝 (base p), ∃ a, Pocket (fit p v) a L R := by
  obtain ⟨_,_,_,_,_,h,_⟩ := s.roots
  obtain ⟨a,ha,hs,hz,_⟩ := branch (p:=p) (v:=base p) hp.hp.2.2.2 s.hy s.he
    (good_det (enclosed_good h.surrounds s.he))
  have hi : (fit p (base p)).field.eval (a (base p))=0 := by simpa [ha] using s.he
  have hh : ∀ t∈Icc L R, HasRay (fit p (base p)).field (a (base p)) t := by
    rw [original,ha];exact s.ret
  have hn : Confinement.delta (fit p (base p)).field (a (base p)) L<0 := by simpa [ha] using s.neg
  have hg : 0<Confinement.delta (fit p (base p)).field (a (base p)) R := by simpa [ha] using s.pos
  have ht : ContinuousAt (fun v => (fit p v).field.trace (a v)) (base p) := by
    have hu := hs.continuousAt
    simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
    fun_prop
  have hv : 0<(fit p (base p)).field.trace (a (base p)) := by simpa [ha] using s.ht
  filter_upwards [hz,ht.eventually_mem (Ioi_mem_nhds hv),fixed_band hs hh hi,
    hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (by rw [ha];exact s.hy)),
    (fixed_ray hs (hh _ ⟨le_rfl,s.lt.le⟩) hi).eventually_mem (Iio_mem_nhds hn),
    (fixed_ray hs (hh _ ⟨s.lt.le,le_rfl⟩) hi).eventually_mem (Ioi_mem_nhds hg)] with v he ht hr hy h₁ h₂
  exact ⟨_,he,hy,ht,s.lt,hr,h₁,h₂⟩

end Pocket
end Chambers.Ascend
