import CrowdOut261
import CrowdLand261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Node.Elliptic (F M reachTime detM_pos rate_sign D_pos)
variable {f : Coeff} {a b t : ℝ} {s : Plane}

theorem edge_ground {p : Offset.Raw} (h : Model p) (hg : 0≤p.g) {s m : Plane}
    (hm : vel p.make m=0) (hy : 0≤m.2) (hx : m.1≤0) (ht : 0<tr p.make m) (hd : 0<det p.make m)
    (hs : vel p.make s=0) (hu : s.2≤0) (hv : 0≤s.1) (hk : det p.make s<0)
    (hn : ¬(s.2<0 ∧ 0<m.2 ∧ 0<p.g)) : ∃u,Ground p s.1 u m.2 := by
  have hy : 0<m.2 := by
    apply hy.lt_of_ne
    intro hp
    rw [eq_comm] at hp
    simp [tr,det,Offset.Raw.make,hp] at ht hd
    have hu : 0≤p.d+2*p.q*m.1 := by linarith only [ht,hx]
    linarith only [hd,mul_nonpos_of_nonneg_of_nonpos hu hx]
  have hb : s.2=0 := by
    by_contra he
    have hz := hu.lt_of_ne he
    exact hn ⟨hz,hy,hg.lt_of_ne' (h.no_flat hm hy hs hk hz)⟩
  have hx : 0<s.1 := by
    apply hv.lt_of_ne
    intro he;simp [Offset.Raw.make,det,hb,he.symm] at hk
  have ha := (rectangular _).xy hs
  have hg : p.g=0 := by simpa [Offset.Raw.make,hb] using ha.symm
  have he : s=(s.1,0) := Prod.ext rfl hb
  exact h.ground hg (he ▸ hs) (he ▸ hk) hx hm hy ht

namespace Venture
variable (h : Venture a b f s)
include h
theorem position (p : Plane) : Continuous (fun t=>imageAt a (F a b f t) p) :=
  continuous_iff_continuousAt.mpr (fun t=>
    ((h.base t).continuous_position p).comp (Node.Elliptic.continuousF a b f).continuousAt)
theorem entry (i : Fin 12) : Continuous (fun t=>temp a (F a b f t) i) :=
  continuous_iff_continuousAt.mpr (fun t=>(continuous_apply i).continuousAt.comp
    ((h.base t).continuous_temp.comp (Node.Elliptic.continuousF a b f).continuousAt))

theorem offshore_open : IsOpen {t | Offshore a (F a b f t) s} :=
  (isOpen_lt (h.position s).snd continuous_const).inter
    ((isOpen_lt continuous_const (h.position 0).snd).inter (isOpen_lt continuous_const (h.entry 6)))

theorem shore : ∃t≤0,¬Offshore a (F a b f t) s := by
  let r := Node.Elliptic.rate a b (jac f 0)
  let d := Node.Elliptic.D a b * tr f 0
  have hd : 0<d := mul_pos (D_pos h.pos) h.source
  let t := r/d
  have ht : t≤0 := (div_neg_of_neg_of_pos h.falls hd).le
  refine ⟨t,ht,fun he=>?_⟩
  have hh := focal (h.afloat ht he).active
  have hf : Node.Focus (jac (F a b f t) 0) := by rwa [Node.Focus,trace_jac,determinant_jac]
  have hu := rate_sign h.pos hf
  have hk : Node.Elliptic.rate a b (jac (F a b f t) 0)=0 := by
    rw [F,Node.jac_left,Node.Elliptic.flow,trace_jac]
    change r-t*d=0
    rw [show t*d=r from div_mul_cancel₀ _ hd.ne',sub_self]
  rw [hk,neg_zero,mul_zero] at hu
  exact hu.false

theorem exit (he : Offshore a f s) :
    ∃t<0,¬Offshore a (F a b f t) s ∧ ∀u∈Ioc t 0,Offshore a (F a b f u) s := by
  obtain ⟨v,hv,hw⟩ := h.shore
  let S := Icc v 0 ∩ {t | Offshore a (F a b f t) s}ᶜ
  have ht : IsCompact S := isCompact_Icc.inter_right h.offshore_open.isClosed_compl
  obtain ⟨t,ht,hmax⟩ := ht.exists_isMaxOn (show S.Nonempty from ⟨v,⟨le_rfl,hv⟩,hw⟩) continuousOn_id
  have hz : t<0 := ht.1.2.lt_of_ne (by
    intro hr
    have h₀ := ht.2
    change ¬ Offshore a (F a b f t) s at h₀
    rw [hr,Node.Elliptic.start] at h₀
    exact h₀ he)
  refine ⟨t,hz,ht.2,?_⟩
  intro u hu
  by_contra hh
  exact hu.1.not_ge (hmax ⟨⟨ht.1.1.trans hu.1.le,hu.2⟩,hh⟩)
end Venture
end Chambers.Fence.Crowd
