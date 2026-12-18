import AscendTerraceMove261
import AscendTerracePast261

/-! Two persistent signs of an ordinary return. A mark
above the trace sheet with those signs is a source. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement One.Stable
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {m : Plane} {L R x : ℝ}

structure Dip (p : Params) (m : Plane) (L R : ℝ) : Prop where
  he : p.field.eval m=0
  hy : 0<m.2
  lt : L<R
  ret : ∀ t∈Icc L R, HasRay p.field m t
  neg : Confinement.delta p.field m L<0
  pos : 0<Confinement.delta p.field m R

namespace Dip
variable (s : Dip p m L R)
include s

theorem repeller : ∃ c∈Ioo L R,Cross p m c ∧ 0≤deriv (Confinement.delta p.field m) c := by
  let D := Confinement.delta p.field m
  obtain ⟨u,hu,hu',hg⟩ := find_cross true (f:=D) s.lt
    (fun r h => ((s.ret r h).regular s.he).1.sub analyticAt_id) ⟨s.neg.le,s.pos.le⟩
  have hl : L<u := lt_of_le_of_ne hu.1 (fun hh => s.neg.ne (hh.symm ▸ hu'))
  have hu₀ : u<R := lt_of_le_of_ne hu.2 (fun hh => s.pos.ne' (hh ▸ hu'))
  have H : Cross p m u := ⟨s.he,s.hy,s.ret _ hu,sub_eq_zero.mp hu'⟩
  exact ⟨u,⟨hl,hu₀⟩,H,hg⟩

theorem strong (h : LargerSide p) (hm : 0<height p (base p)) : Pocket p m L R := by
  have he := s.he
  have hy := s.hy
  refine ⟨he,hy,?_,s.lt,s.ret,s.neg,s.pos⟩
  have ha := (wide_alpha h).mpr hm
  have ht : p.field.trace m≠0 := fun hh => ha.ne (wide_vertex h he hy hh).2
  obtain ⟨u,_,H,_⟩ := s.repeller
  have hn := strong_orbit H.periodic he (horiz p) ht H.surrounds
  rcases Params.sign_of_upper_mark h.hp hy ⟨_,hn⟩ with hu|hu|hu
  · exact (ha.not_ge hu.2.le).elim
  · exact (ht hu.1).elim
  exact hu.1

theorem keep (hp : LargerSide p) :
    ∀ᶠ v in 𝓝 (base p), ∃ a, Dip (fit p v) a L R := by
  obtain ⟨_,_,h,_⟩ := s.repeller
  obtain ⟨a,ha,hs,hz,_⟩ := branch (p:=p) (v:=base p) hp.hp.2.2.2 s.hy s.he
    (good_det (enclosed_good h.surrounds s.he))
  have hi : (fit p (base p)).field.eval (a (base p))=0 := by simpa [ha] using s.he
  have hh : ∀ t∈Icc L R, HasRay (fit p (base p)).field (a (base p)) t := by
    rw [original,ha];exact s.ret
  have hn : Confinement.delta (fit p (base p)).field (a (base p)) L<0 := by simpa [ha] using s.neg
  have hg : 0<Confinement.delta (fit p (base p)).field (a (base p)) R := by simpa [ha] using s.pos
  filter_upwards [hz,fixed_band hs hh hi,
    hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (by rw [ha];exact s.hy)),
    (fixed_ray hs (hh _ ⟨le_rfl,s.lt.le⟩) hi).eventually_mem (Iio_mem_nhds hn),
    (fixed_ray hs (hh _ ⟨s.lt.le,le_rfl⟩) hi).eventually_mem (Ioi_mem_nhds hg)] with v he hr hy h₁ h₂
  exact ⟨_,he,hy,s.lt,hr,h₁,h₂⟩

end Dip

theorem Well.weak_dip (w : Well p m) (hf : (Limit.fixed (model p)).Finite)
    (ht : p.field.trace m=0) (hn : Hopf.first (model p) m<0) (hx : Cross p m x)
    (u : Flight p) : ∃ L R,Dip p m L R := by
  obtain ⟨R,hR,hret,hr⟩ := w.weak_past hf ht hn hx u
  obtain ⟨L,hL,hl⟩ := negative_test ((evalu _ _).symm.trans w.zero) ((trace _ _).symm.trans ht)
    ((determinant _ _).symm.trans_gt w.positive) hn hx.ray.pos
  refine ⟨L,R,w.zero,w.upper,hL.2.trans hR,?_,hl,hr⟩
  intro t hv
  rcases le_total t x with h|h
  · exact disk_return hx.periodic hx.surrounds hx.zero (horiz p) hx.ray.pos hx.launch_mem _ ⟨hL.1.trans_le hv.1,h⟩
  exact hret _ ⟨h,hv.2⟩

end Chambers.Ascend