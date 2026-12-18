import SecProfile261

/-! The change of angular coordinate is a bijection
on each circle and is odd on the plane. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Map
open Chambers.Affine
variable {a b h : ℝ} {p q : Plane}

theorem upper_V (hg : Gap a b h) (hy : 0<p.2) : 0<V a b h p := by
  have hp : p≠0 := by rintro rfl;exact lt_irrefl _ hy
  let v := Real.sqrt (Affine.sq p)
  have hv : 0<v := Real.sqrt_pos.mpr (sq_pos hp)
  have he : Affine.sq p=v^2 := (Real.sq_sqrt (sq_pos hp).le).symm
  obtain ⟨hx,ha⟩ := arc_spec hv he hy.le
  have hx₁ : -v<p.1 := hx.1.lt_of_ne (by intro hn;unfold Affine.sq at he;rw [←hn] at he;nlinarith only [he,hy])
  have hx₂ : p.1<v := hx.2.lt_of_ne (by intro hn;unfold Affine.sq at he;rw [hn] at he;nlinarith only [he,hy])
  have h₁ := increasing hg hv ⟨le_rfl,hx.1.trans hx.2⟩ hx hx₁
  have h₂ := increasing hg hv hx ⟨hx.1.trans hx.2,le_rfl⟩ hx₂
  rw [(outer hg hv).1,←arc_eq hg hv hx,ha] at h₁
  rw [(outer hg hv).2,←arc_eq hg hv hx,ha] at h₂
  apply pos_of_mul_pos_right _ (sq_nonneg p.2)
  nlinarith only [h₁,h₂,he,xwall a b h p]

theorem V_pos (hg : Gap a b h) (p : Plane) : 0<V a b h p := by
  rcases lt_trichotomy p.2 0 with hh|hh|hh
  · rw [←(mirror ..).2];exact upper_V hg (neg_pos.mpr hh)
  · by_cases hn : p.1=0
    · simp [V,hh,hn]
    have he : V a b h p=3*a/(a+2*b) := by
      simp [V,Q,Affine.sq,hh];field_simp [(denom hg).ne'];ring
    rw [he];exact div_pos (mul_pos (by norm_num) hg.1) (denom hg)
  exact upper_V hg hh

theorem L_pos (hg : Gap a b h) (p : Plane) : 0<L a b h p := Real.sqrt_pos.mpr (V_pos hg p)
theorem L_sq (hg : Gap a b h) (p : Plane) : L a b h p^2=V a b h p := Real.sq_sqrt (V_pos hg p).le

theorem square (hg : Gap a b h) (p : Plane) : Affine.sq (map a b h p)=Affine.sq p := by
  change X a b h p^2+(p.2*L a b h p)^2=_
  rw [mul_pow,L_sq hg,xwall]

theorem upper_iff (hg : Gap a b h) (p : Plane) : 0≤(map a b h p).2 ↔ 0≤p.2 :=
  mul_nonneg_iff_of_pos_right (L_pos hg p)

theorem map_zero (a b h : ℝ) : map a b h 0=0 := axis _ _ _ 0
theorem nonzero (hg : Gap a b h) (hp : p≠0) : map a b h p≠0 := by
  have ht := (square hg p).symm ▸ sq_pos hp
  intro he;rw [he] at ht;simp [Affine.sq] at ht

theorem upper_inj (hg : Gap a b h) (hy : 0≤p.2) (he : map a b h p=map a b h q) : p=q := by
  have hu : 0≤q.2 := (upper_iff hg _).mp (he ▸ (upper_iff hg _).mpr hy)
  by_cases hp : p=0
  · by_contra hn
    exact nonzero hg (by intro h;exact hn (hp.trans h.symm)) (he.symm.trans (by rw [hp,map_zero]))
  let v := Real.sqrt (Affine.sq p)
  have hv : 0<v := Real.sqrt_pos.mpr (sq_pos hp)
  have hs : Affine.sq p=v^2 := (Real.sq_sqrt (sq_pos hp).le).symm
  have ht : Affine.sq q=v^2 := by rw [←square hg q,←he,square hg p,hs]
  obtain ⟨hx,hx'⟩ := arc_spec hv hs hy
  obtain ⟨hz,hz'⟩ := arc_spec hv ht hu
  have hk : profile a b h v p.1=profile a b h v q.1 := by
    rw [←arc_eq hg hv hx,←arc_eq hg hv hz,hx',hz'];exact congrArg Prod.fst he
  exact hx'.symm.trans (((congrArg (arc v)) ((increasing hg hv).injOn hx hz hk)).trans hz')

theorem upper_surj (hg : Gap a b h) (hy : 0≤p.2) : ∃ q, map a b h q=p := by
  by_cases hp : p=0
  · exact ⟨0,(map_zero ..).trans hp.symm⟩
  let v := Real.sqrt (Affine.sq p)
  have hv : 0<v := Real.sqrt_pos.mpr (sq_pos hp)
  have hs : Affine.sq p=v^2 := (Real.sq_sqrt (sq_pos hp).le).symm
  obtain ⟨hx,hx'⟩ := arc_spec hv hs hy
  have hq : p.1 ∈ Icc (profile a b h v (-v)) (profile a b h v v) := by
    rw [(outer hg hv).1,(outer hg hv).2];exact hx
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (hx.1.trans hx.2) (profile_cont ..).continuousOn hq
  refine ⟨arc v x,?_⟩
  have hv' := (square hg (arc v x)).trans (on_arc hv hx).1
  have hu := (upper_iff hg (arc v x)).mpr (Real.sqrt_nonneg _)
  have ht := (arc_spec hv hv' hu).2
  rw [show (map a b h (arc v x)).1=p.1 from (arc_eq hg hv hx).trans he,hx'] at ht
  exact ht.symm

theorem bijective (hg : Gap a b h) : Bijective (map a b h) := by
  constructor
  · intro p q he
    rcases le_total 0 p.2 with hp|hp
    · exact upper_inj hg hp he
    apply neg_injective
    exact upper_inj (p:= -p) hg (neg_nonneg.mpr hp) (by rw [map_neg,map_neg,he])
  intro p;rcases le_total 0 p.2 with hp|hp
  · exact upper_surj hg hp
  obtain ⟨q,hq⟩ := upper_surj (p:= -p) hg (neg_nonneg.mpr hp)
  exact ⟨-q,by rw [map_neg,hq,neg_neg]⟩

def back (a b h : ℝ) := invFun (map a b h)
theorem back_map (hg : Gap a b h) : LeftInverse (back a b h) (map a b h) := leftInverse_invFun (bijective hg).1
theorem map_back (hg : Gap a b h) : RightInverse (back a b h) (map a b h) := rightInverse_invFun (bijective hg).2

end Chambers.SecWeak.Map
