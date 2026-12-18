import SkiesDiskKeep261

/-! Affine inward comparison in the two secant sectors. -/
open Set Function
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies Chart
def Active (w : Data) := w.Right ∨ ∃N:Network w.f,N.Pivot w.r
namespace Roots
variable {w z : Data} {g : Coeff} (h : w.Roots) {M : Matrix2} {u : Plane}
include h

theorem west_safe (he : w.Left) (hd : 0≤w.U₂ w.v) (hb : ∀N : Network w.f, ¬N.Pivot w.r) :
    w.target∈TraceWall.locus (-1) 1 := by
  obtain ⟨hp,hr⟩ := h.left_needs he
  have hg := h.after_gate hp.le
  apply h.wall hg _ (by norm_num) one_ne_zero (by simpa using hr) (by simpa using hd)
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨x,hx⟩ := N.pivot_of_three h.chart.infty.1 h.regular_roots h.chart.infty.2
  rcases h.focus hg hx.zero hx.focus with rfl|rfl
  · exact h.no_finite hx he
  exact hb _ hx

theorem east_sole {q : Plane} (hq : q.2<0) (hz : vel w.f q=0) : q=w.r := by
  rcases h.every_zero hz with he|he|he|he
  · rw [he,w.pole] at hq;exact (hq.not_gt (one_div_pos.mpr h.posA)).elim
  · have hh : w.q.2=1/w.C := by simp [Data.q,row,FourRoots.Row.q,pt]
    rw [he,hh] at hq;exact (hq.not_gt (one_div_pos.mpr h.hC)).elim
  · exact he
  rw [he,w.seat] at hq;exact (hq.not_gt (one_div_pos.mpr h.posB)).elim

theorem east_shade {s : ℝ} (hs : s≤w.excess) (hd : 0<w.U₂ w.v) : 0<(w.shade s).U₂ (w.shade s).v := by
  change 0<(w.skew (s-w.excess)).U₂ w.v
  rw [w.skew_rate];linarith only [hs,hd]

theorem east_earlier {s : ℝ} (hs : s≤w.excess) (hd : 0<w.U₂ w.v)
    (he : (w.shade s).Right) : w.Right := by
  have ht : w.excess-s ≤ (w.shade s).U₂ (w.shade s).v := by
    change w.excess-s ≤ (w.skew (s-w.excess)).U₂ w.v
    rw [w.skew_rate];linarith only [hd]
  have hu := (h.shade_good s).skew_right he (sub_nonneg.mpr hs) ht
  rw [show (w.shade s).skew (w.excess-s)=w by
    change {w with d:=w.d+(s-w.excess)+(w.excess-s)}=w
    rw [show w.d+(s-w.excess)+(w.excess-s)=w.d by ring]] at hu
  exact hu

theorem from_active (ha : w.Active) (hw : 0<w.U₂ w.v)
    (hz : vel g w.r=0) (hd : 0<det g w.r) (ht : 0<tr g w.r) (hs : SimpleZeros g) (hi : ¬badInfinity g)
    (he : ∀x,x.2<0 → 0<w.splitLine x → (vel g x=0 → x=w.r) ∧ wedge (vel w.f x) (vel g x)≤0)
    (hu : ∀x,x.2<0 → 0<w.arcSplit (x,0) → ang g x=0 → wedge (hom w.f x 0) (hom g x 0)<0) :
    Tests.Present (field g) w.r := by
  rcases ha with ha|⟨N,hN⟩
  · have hv : 0<tr w.f w.r := by rw [h.east_sign];exact div_pos hw h.v
    have hf : handed w.f w.r≤0 := by
      rw [handed,Tilt.hand h.chart.1]
      exact mul_nonpos_of_nonneg_of_nonpos hv.le (by rw [w.mark];exact (div_neg_of_neg_of_pos (by norm_num) h.v).le)
    apply Binest.carry ha h.zn.2.2 (mul_pos hv ht) hz hd hs hi
    intro K hK x hx
    obtain ⟨hy,hL⟩ := h.east_disk hK hx
    exact ⟨(he _ hy hL).1,mul_nonneg_of_nonpos_of_nonpos hf (he _ hy hL).2⟩
  exact h.blockR hN hz hd ht hs hi he hu

theorem cartW {K : Set Plane} (hc : Binest.Circle w.f w.p K) (hd : w.d<0)
    (hz : z.Roots) (hz' : z.d<0) (hM : 0<determinant M) (hp : act M w.p+u=z.p)
    (he : ∀x∈Binest.Disk w.p K, (vel z.f (act M x+u)=0 → x=w.p) ∧
      wedge (act M (vel w.f x)) (vel z.f (act M x+u))≤0) :
    ∃L,Binest.Circle z.f z.p L ∧ Binest.Disk z.p L⊆Wheel.place M u '' Binest.Disk w.p K := by
  obtain ⟨b,hb⟩ := lift_frame (change_spec M u w.f hM.ne') z.f
  have ht : tr w.f w.p<0 := by rw [h.west_sign];exact div_neg_of_neg_of_pos hd h.posA
  have hf : handed w.f w.p≤0 := by
    rw [handed,Tilt.hand h.chart.1]
    exact mul_nonpos_of_nonpos_of_nonneg ht.le (by rw [w.pole];exact (one_div_pos.mpr h.posA).le)
  have hd' := hb.eigenvalues w.p
  rw [hp] at hd'
  have ht' : tr b w.p<0 := by rw [←hd'.1,hz.west_sign];exact div_neg_of_neg_of_pos hz' hz.posA
  obtain ⟨L,hL,hL'⟩ := sink_retain hc ht ((frame_zeros hb _).mp (hp.symm ▸ hz.zn.1))
    (hd'.2 ▸ hz.marked.1.2) ht' (simple_push hb.inverse hz.regular_roots) (mt hb.infinity hz.chart.infty.1)
    (fun x hx hq=>(he _ hx).1 ((frame_zeros hb _).mpr hq))
    (fun x hx=>mul_nonneg_of_nonpos_of_nonpos hf (nonpos_of_mul_nonpos_right
      (by rw [←act_wedge,←hb.forward];exact (he _ hx).2) hM))
  rw [←hp]
  refine ⟨_,hL.push hb,?_⟩
  intro x hx
  obtain ⟨q,rfl⟩ := surj_frame hb x
  exact ⟨q,hL' (Binest.disk_push hb hx),rfl⟩

end Roots
end Chambers.Trine.Data