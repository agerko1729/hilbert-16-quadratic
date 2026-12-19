/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendDuneNode261

noncomputable section
namespace ChamberInputs.SmallSource
open Set FourCycles FourCycles.Oblique FourCycles.Perko.Chart
variable {p:Params} {m:Plane}
theorem no_double_root {c : Perko.Chart} {a : Plane}
    (hm : a ∈ c.field.marks) (hy : 0 < a.2) (hb : 0 < c.B) (r : ℝ)
    (hpoly : ∀ y : ℝ, c.B*y^2+c.d*y-(1+2*c.q)*c.g = c.B*(y-r)^2) : False := by
  obtain ⟨Γ, ⟨⟨z, hz, hm, ⟨T, hT, hp⟩, rfl⟩, _⟩, _, hs⟩ := hm
  let L : Loop c.field := ⟨z,hz,hm,T,hT,hp⟩
  have hy' : ∀ t, 0 < y L t := by
    rcases half_plane L with h | h
    · exact h
    have he := frame.surrounds_level (L := L) hs
    simp only [height] at he
    obtain ⟨_,t,ht⟩ := he
    exact (hy.not_gt (ht.trans (h t))).elim
  have hdamp (t : ℝ) : c.damping (y L t) = c.B*(y L t-r)^2/(y L t) := by
    apply (eq_div_iff (hy' t).ne').mpr
    unfold damping
    rw [sub_mul,div_mul_cancel₀ _ (hy' t).ne']
    linarith only [hpoly (y L t)]
  have hzero (t : ℝ) (h : c.damping (y L t) = 0) : y L t = r := by
    rw [hdamp,div_eq_zero_iff] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (h.resolve_right (hy' t).ne')).resolve_left hb.ne'))
  obtain ⟨E,hp,hd⟩ := periodic_energy L
  have hmon : Monotone E := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro t
    rw [(hd t).deriv,hdamp]
    exact mul_nonneg (div_nonneg (mul_nonneg hb.le (sq_nonneg _)) (hy' t).le) (sq_nonneg _)
  have he (s : ℝ) : deriv E s = 0 := by
    have hh (t : ℝ) : E t = E s := by
      obtain ⟨u,hu,he⟩ := hp.exists_mem_Ioc L.pos t s
      rw [he]
      exact le_antisymm ((hmon hu.2).trans_eq (hp s)) (hmon hu.1.le)
    exact (show IsLocalMin E s from Filter.Eventually.of_forall fun t => (hh t).ge).deriv_eq_zero
  let f := fun s => (y L s-r)^2
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have h := he s
    rw [(hd s).deriv,mul_eq_zero,sq_eq_zero_iff] at h
    refine (((y_velocity L s).sub_const r).pow 2).congr_deriv ?_
    rcases h with h | h
    · simp [hzero _ h]
    · have hv := (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
      simp [hv]
  obtain ⟨u,hu⟩ := damping_zero L
  apply frame.nonconstant L r
  intro s
  rw [height]
  have hh := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) s u
  change (y L s-r)^2 = (y L u-r)^2 at hh
  rw [hzero u hu, sub_self,zero_pow (by norm_num : 2 ≠ 0)] at hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
theorem strict {c:Perko.Chart} {a:Plane} (hm:a∈c.field.marks) (hy:0<a.2) (hb:0<c.B) :
    c.d^2+4*c.B*(1+2*c.q)*c.g≠0 := by
  intro he
  apply no_double_root hm hy hb (-c.d/(2*c.B))
  intro y
  field_simp
  linarith only [he]

theorem negative (d:Definite.Direction p) (hc:p.C<0) : d.v.C<0 := by
  have hh:d.v.q*c p d.r=d.r:=div_mul_cancel₀ _ d.det.ne'
  have hr:0<d.r:=hh ▸ mul_pos d.index d.det
  have he:d.r*(p.k*d.r-1)<0:=by linarith only [d.root,hc]
  have hv:=neg_of_mul_neg_right he hr.le
  change p.q*(p.q*d.v.q-1)<0
  apply mul_neg_of_pos_of_neg d.q
  apply neg_of_mul_neg_left (b:=c p d.r) _ d.det.le
  rw [sub_mul,mul_assoc,hh,one_mul]
  unfold Params.k at hv
  unfold c;linarith only [hv]

theorem nonline (d : Definite.Direction p) (hC:p.C<0) (hq : 1 < d.v.q)
    (ht : 0 < d.v.B) (hb : 0<p.β) (hsum : 0<p.α+p.β)
    (hm : m ∈ p.field.marks) (hy : 0 < m.2) (hs : 0 < p.field.trace m) : d.v.g ≠ 0 := by
  intro hg
  let a := d.change.map m
  have hya : 0 < a.2 := d.upper ((disk_marks p.field).subset_good hm) hy
  obtain ⟨Γ,hΓ⟩ := hm
  have hmark : a ∈ d.v.field.marks := ⟨_,d.change.nest hΓ⟩
  obtain ⟨_, ⟨⟨z, hz, hm, ⟨T, hT, hp⟩, rfl⟩, _⟩, he, hsur⟩ := hmark
  let L : Loop d.v.field := ⟨z, hz, hm, T, hT, hp⟩
  have hpos : ∀ s, 0 < y L s := by
    rcases half_plane L with h₁|h₂
    · exact h₁
    have hq := frame.surrounds_level (L:=L) hsur
    simp only [height] at hq
    obtain ⟨s,hs⟩ := hq.2
    exact ((hya.trans hs).not_gt (h₂ s)).elim
  have hx : a.1 = 0 := by
    have hu := congrArg Prod.snd he
    dsimp [Field.eval,Perko.Chart.field,Poly.eval] at hu
    rw [hg] at hu
    exact (mul_eq_zero.mp (show a.1*a.2=0 by linarith only [hu])).resolve_right hya.ne'
  have hr : d.v.R a.2 = 0 := by
    have hu := congrArg Prod.fst he
    have ha : (0,a.2) = a := Prod.ext hx.symm rfl
    unfold Perko.Chart.R
    rw [hg,neg_zero,zero_div,ha]
    exact hu
  have ht' : 0 < d.v.damping a.2 := by
    have hh : 0 < d.v.field.trace a := (d.trace m).trans_gt hs
    dsimp [Field.trace,Perko.Chart.field,Poly.dx,Poly.dy] at hh
    rw [hx] at hh
    simp only [damping,hg,mul_zero,zero_div,sub_zero]
    linarith only [hh]
  obtain ⟨t,hzero⟩ := damping_zero L
  let M := y L t
  have hM : 0 < M := hpos t
  have heq : d.v.d = -d.v.B*(0+M) := by
    change d.v.damping M = 0 at hzero
    simp only [damping,hg,mul_zero,zero_div,sub_zero] at hzero
    linarith only [hzero]
  have hprod : d.P*d.v.g = -d.v.B*0*M := by rw [hg]; ring
  have hu : M < a.2 := by
    have hh := ht'
    simp only [damping,hg,mul_zero,zero_div,sub_zero,heq] at hh
    by_contra! hf
    linarith only [hh,mul_le_mul_of_nonneg_left hf ht.le]
  obtain ⟨S⟩ := frame.nonempty_span L (hor_T d.v)
  have hlo : (L.z S.a).2 ≤ M := by simpa only [height] using S.lo t
  have hR := (restoring_signs L hpos S a hsur he).1 M ⟨hlo,hu⟩
  have hpoly : d.poly M = 0 := by rw [d.damping_roots heq hprod,sub_self,mul_zero]
  have hhi := ((d.positive hpoly hM.ne').mp hR).2
  have hn := d.Nsign.mpr ht
  have hj : 0 < d.v.j := line_intercept d hg
    ⟨d.low_positive hM hn hb hsum (d.divpoly_roots heq hprod), (d.X_mono hM).trans hhi⟩
  have hc:=negative d hC
  obtain ⟨b,hb,h⟩ := nodal_force hg hq hc hj ht hya hr ht'
  exact damping_above_force L hb.ne (fun t => h _ (hpos t))


end ChamberInputs.SmallSource
