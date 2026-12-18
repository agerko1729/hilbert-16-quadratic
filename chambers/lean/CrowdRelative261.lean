import CrowdUniqueness261
import EllipticAccess261

/-! The continuous choice of rectangular chart from EllipticOpen261
also carries arbitrary open neighborhoods of a marked chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Chart
open Node.Elliptic (align align_det align_edge)
open Offset (Raw)
variable {f g : Coeff} {A : Matrix2} {u : Plane} {E : Coeff → Prop}

def Relative (E : Coeff → Prop) (f : Coeff) := ∃ A u g, 0<determinant A ∧ Pushes A u f g ∧ Rect g ∧ E g

theorem Relative.pull (h : Relative E g) (hp : Pushes A u f g) (hd : 0<determinant A) : Relative E f := by
  obtain ⟨B,v,k,hB,hk,hr,hh⟩ := h
  exact ⟨_,_,_,by rw [det_comp];exact mul_pos hB hd,hp.comp hk,hr,hh⟩

theorem near_rect (h : Rect f) (hq : 1-f 3≠0) (hv : ∀ᶠ g in 𝓝 f,E g) : ∀ᶠ g in 𝓝 f, Relative E g := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hn : f 10 ≠ 0 := by rw [h₄];exact one_ne_zero
  have hh : Chambers.turn f (1,0)≠0 := by simpa [Chambers.turn,h₄] using hq
  obtain ⟨r,he,hr,hs⟩ := root_branch' hh (by simp) (by simp [ang,hom,h₃])
  let M := fun g => Node.Elliptic.align (r g)
  let G := fun g => change (M g) 0 g
  have hM : M f=Id2 := by simp [M,Node.Elliptic.align,he,Id2]
  have he' : G f=f := by rw [show G f=change (M f) 0 f from rfl,hM,change_id]
  have hmc : ContinuousAt M f := by unfold M Node.Elliptic.align;fun_prop
  have hgc : ContinuousAt G f := change_contAt hmc continuousAt_const continuousAt_id (by rw [hM];exact id_pos.ne')
  have hc (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) f := (continuous_apply i).continuousAt
  have hpc : ContinuousAt Chart.process f := by
    apply change_contAt (M := Chart.shear) (v := Chart.offset) _ _ continuousAt_id (shear_direct hn).ne'
    · exact ((hc 10).prodMk continuousAt_const).prodMk ((hc 11).prodMk (hc 10))
    exact ((hc 8).sub (((hc 7).mul (hc 11)).div (hc 10) hn)).prodMk (hc 7)
  have he'' : Chart.process f=f := by
    rw [Chart.process,show Chart.shear f=Id2 by simp [Chart.shear,Id2,h₄,h₅],
      show Chart.offset f=0 by simp [Chart.offset,h₁,h₂],change_id]
  have hl : Tendsto G (𝓝 f) (𝓝 f) := by simpa only [he'] using hgc.tendsto
  have hk : Tendsto Chart.process (𝓝 f) (𝓝 f) := by simpa only [he''] using hpc.tendsto
  filter_upwards [hs,hl.eventually ((hc 10).eventually_ne hn),(hk.comp hl).eventually hv] with g hs hn hr
  have hm : 0<determinant (M g) := (align_det _).symm ▸ sq_pos hs.1
  have hp : Pushes (M g) 0 g (G g) := change_spec _ _ _ hm.ne'
  have he := hp.angular (r g)
  rw [show act (M g) (r g)=(Affine.sq (r g),0) from align_edge _,hs.2,mul_zero] at he
  simp [ang,hom,(sq_pos hs.1).ne'] at he
  have hd := shear_direct hn
  exact Relative.pull ⟨_,_,_,hd,change_spec _ _ _ hd.ne',Chart.processed hn he,hr⟩ hp hm

theorem Relative.near (h : Relative (fun k=>1-k 3≠0 ∧ ∀ᶠ g in 𝓝 k,E g) f) : ∀ᶠ g in 𝓝 f, Relative E g := by
  obtain ⟨A,u,k,hd,hp,hr,hv⟩ := h
  have ht : Tendsto (change A u) (𝓝 f) (𝓝 k) := by
    rw [hp.unique (change_spec _ _ _ hd.ne')]
    exact (change_contAt continuousAt_const continuousAt_const continuousAt_id hd.ne').tendsto
  filter_upwards [ht.eventually (near_rect hr hv.1 hv.2)] with g hg
  exact hg.pull (change_spec _ _ _ hd.ne') hd


def Usable (f : Coeff) := ∀k : Raw,k.make=f → Model k ∧ k.B≠0 ∧ ∀z,z.2<0 → ¬Carries k z

theorem Only.relative {p : Raw} {m : Plane} (h : Only p.make m) (ho : Model p)
    (hy : 0<m.2) (hs : SimpleZeros p.make) (hc : ¬circuit p.make) (hb : p.B≠0)
    (hp : Pushes A u f p.make) (hd : 0<determinant A) : ∀ᶠ g in 𝓝 f,Relative Usable g := by
  apply Relative.near
  refine ⟨_,_,_,hd,hp,rectangular _,(sub_pos.mpr ho.hi).ne',?_⟩
  have c (i : Fin 12) : ContinuousAt (fun g : Coeff => g i) p.make := (continuous_apply i).continuousAt
  have hw : Continuous (fun g : Coeff => (g 4)^2+4*(1-g 3)*g 5) := by fun_prop
  filter_upwards [h.downstairs hs ho.inf hc hy,(c 3).eventually_const_lt ho.lo,(c 3).eventually_lt_const ho.hi,
    (c 4).eventually_ne hb,hw.continuousAt.eventually_lt_const ho.gap] with g hh ha hb hd ht k he
  subst g
  exact ⟨⟨ha,hb,ht⟩,hd,hh k rfl⟩

theorem Usable.good {p : Raw} {m : Plane}
    (h : Usable p.make) (hf : ¬badFinite p.make) (ha : Tests.At p.make m) (hy : 0<m.2)
    (hu : Full p.make) : Only p.make m ∧ Check p.make m := by
  obtain ⟨ho,hb,hv⟩ := h p rfl
  constructor
  · intro z hz
    by_contra he
    have hn := Sense.opposite ha.zero hz.zero he (focal ha) (focal hz)
    simp [Network.sense,jac,Raw.make] at hn
    rcases hz.showUp with hw|hw
    · exact hf ⟨z,hz.zero,.inr ⟨hz.det,(field_trace _ _).symm.trans hw⟩⟩
    exact hv _ (neg_of_mul_neg_right hn hy.le) (carries_iff.mpr hw)
  by_cases hg : p.g=0
  · exact ho.line_check hg hb ha.zero
  exact mark_check ho hg hb hu ha hy

theorem Relative.regular (h : Relative Usable f) (hr : Wheel.Rotor f) (hu : Full f)
    (hf : ¬badFinite f) (hi : ¬badInfinity f) (hc : ¬circuit f) (hd : 0<det f 0)
    (hh : Tests.Forced f 0) (ht : tr f 0≠0) : f∈U := by
  obtain ⟨A,u,g,hA,hg,hR,hp⟩ := h
  let p := unpack g
  have he : p.make=g := unpack_spec hR
  rw [←he] at hg hp
  have ha : Tests.At f 0 := ⟨hr.base,hd,.inr (hh.self_of_nhds hr.base)⟩
  obtain ⟨h₁,h₂⟩ := hp.good (mt hg.inverse.finite hf) (ha.push hg) (rotor_high hg hA hr) (hu.push hg)
  have hh' := (Only.pull hg h₁).around
  have hv := (Check.pull hg h₂ ht (hh.robust hf hi hc hh')).no_neutral hh'
  exact (regular_iff _).mpr (by rintro (he|he|he|he) <;> contradiction)
end Chambers.Fence.Crowd
