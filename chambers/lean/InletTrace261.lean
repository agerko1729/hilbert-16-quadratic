import InletPlateau261

/-! A positive first coefficient prevents any nonzero
    source return from collapsing at the weak focus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Plateau
open Sheet
variable {a:Sheet} (h:a.Plateau)
include h
open FourCycles.Focus.General (mode original poly wave back K R)
open FourCycles.Confinement (freq)
theorem frequency:0<a.ω:=Real.sqrt_pos.mpr h.pos
theorem sqω:a.ω^2=a.Δ:=Real.sq_sqrt h.pos.le
theorem modal:mode (field (a.F 0)) 0=⟨a.q,(2*a.q+a.B-1)/a.ω,(a.q+a.B+a.C-1)/a.ω^2,0,1,1/a.ω⟩:=by
  let f:=field (a.F 0)
  have hh:freq f 0=a.ω:=by rw [freq,field_det,(a.mark 0).2.2];rfl
  have hr:R f 0= -1:=by simp [R,f,field,F,FourCycles.Poly.dx]
  have hb:FourCycles.Focus.General.K f 0=a.ω:=by
    rw [FourCycles.Focus.General.K,hh];simp [f,field,F,FourCycles.Poly.dx]
  change mode f 0=_
  unfold FourCycles.Focus.General.mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,FourCycles.Focus.General.frame,hr,hb]
  simp [original,f,field,F]
  field_simp [h.frequency.ne'];ring_nf;simp

theorem first:Hopf.first (a.F 0) 0*a.ω*a.Δ=a.Λ:=by
  rw [Hopf.first,h.modal,FourCycles.Focus.General.D4_formula]
  unfold Λ Z P
  rw [←h.sqω]
  dsimp
  field_simp [h.frequency.ne'];ring
theorem plus (hl:0<a.Λ):0<Hopf.first (a.F 0) 0:=pos_of_mul_pos_left
  (pos_of_mul_pos_left (hl.trans_eq h.first.symm) h.pos.le) h.frequency.le
end Sheet.Plateau
namespace Hit
open FourCycles.Confinement (ZeroTrace Signed LyapOrder freq)
open FourCycles.Focus.General (mode D4 order F4)
open FourCycles.Flow (field_coefficients)
theorem weak_aux (hz:vel f 0=0) (h:ZeroTrace (field f) 0) (hh:0<Hopf.first f 0):Pushes f:=by
  let A:=mode (field f) 0
  have hn':0<D4 A:=pos_of_mul_pos_right hh (by norm_num)
  let P:LyapOrder (field f) 0 2:=order h (F4 A) hn'.ne'
  have hc:0<P.c:=by
    change 0<freq (field f) 0 / freq (field f) 0 ^ 2 * D4 A
    have:=h.wpos;positivity
  obtain ⟨H⟩:=h.sectionFlow
  have ht:Continuous (fun r:ℝ=>pack (f,r)):=smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hd:=((ht.tendsto 0).eventually (Signed.physical H)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [FourCycles.Confinement.Hopf.outer_sign P h H,hd,self_mem_nhdsWithin] with x hx hd hp _
  simp only [pack,field_coefficients] at hd
  change 0<FourCycles.rayReturn (field f) 0 x-x
  rw [hd hp ((field_eval _ _).trans hz)]
  exact mul_pos hp (pos_of_mul_pos_left hx hc.le)
theorem weak (hz:vel f 0=0) (ht:tr f 0=0) (hd:0<det f 0) (hh:0<Hopf.first f 0):
    Pushes f:=weak_aux hz (Hopf.zeroTrace ht hd) hh
theorem persists (hz:vel f 0=0) (ht:tr f 0=0) (hd:0<det f 0) (hh:0<Hopf.first f 0):
    ∀ᶠ p:Base in 𝓝 (f,0),vel p.1 0=0 → 0<tr p.1 0 → ¬Root p.1 p.2:=by
  obtain ⟨R,hR,hr⟩:=Hopf.cubic hz ht hd hh.ne'
  have h:=Hopf.zeroTrace ht hd
  obtain ⟨H⟩:=h.sectionFlow
  have hy:Continuous (fun p:Base=>(p.1,(0:Plane))):=continuous_fst.prodMk continuous_const
  have hw:=smooth.continuous.tendsto (f,0)
  filter_upwards [(hy.tendsto (f,0)).eventually (hr 1 one_pos),hw.eventually (Signed.physical H),
    hw.eventually (FourCycles.Confinement.Hopf.track H h hR)] with p hsmall he hv hz' ht' hi
  simp only [pack,field_coefficients] at he hv
  have h₀:=(field_eval _ _).trans hz'
  have hd:=hi.2
  unfold D at hd
  rw [he hi.radius h₀] at hd
  have hg:=(mul_eq_zero.mp hd).resolve_left hi.radius.ne'
  obtain ⟨G,hG,hm⟩:=hi.orbit hz'
  have hk:=(hv h₀ G hG ((launch0 p.2).symm ▸ hm)).2 ((FourCycles.Confinement.Hopf.root_iff H _ hi.radius.ne').1 hg)
  have hx:G∈Hopf.small p.1 0 R:=⟨hG,hk⟩
  rw [(hsmall hz').1 (mul_pos ht' hh)] at hx
  exact hx
end Hit
end Chambers.Sct.Inlet
