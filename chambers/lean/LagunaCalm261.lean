import LagunaStorm261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Isle
open Wheel Cut Chambers.Affine
open Rich (den den_peg)
open Glide (I Q F T force extra addend sc ce)
variable {P:Base} {l u:ℝ} {B p:Plane}
structure Calm (P:Base) : Prop where
  high : 0<leadResultant P.W
  wind : Inlet.Laguna.Wind P
  pos : 0<P.a
  time : 0<P.d
  apart : parted P

theorem Calm.ne (h:Calm P) (hp:p∈storm P):p≠0:=fun e=>storm_clear h.wind (e ▸ hp)
theorem Calm.free (h:Calm P) (hp:p∈storm P):den P p≠0:=by
  intro he
  have hh : vel P.W p=0 := by
    unfold Rich.den at he
    have hu : I P p=0 := by nlinarith only [he,sq_nonneg (Q P p)]
    have hv : Q P p=0 := by nlinarith only [he,sq_nonneg (I P p)]
    rw [Glide.force];simp [F,hu,hv]
  rw [(h.apart _ (sky_angle (storm_sub hp)) hh).resolve_left (h.ne hp)] at he
  exact den_peg h.pos he

theorem Calm.enough (h : Calm P) (hd : Pass P B l) :
    ∃e,∀p∈storm P,0<amount P B l e p := by
  have hh : ∀ᶠ e in 𝓝 (0:ℝ),∀p∈storm P,0<e → 0<amount P B l e p := by
    apply (storm_compact h.high).eventually_forall_of_forall_eventually
    intro p hp
    by_cases hx : axis l p=0
    · have hs : 0<bonus P l p := by
        rw [bonus_eq hx]
        apply sky_spin (storm_sub hp) h.apart (h.ne hp)
        intro he
        rw [he] at hx
        simp [axis] at hx
      have hc : Continuous (fun w:ℝ×Plane=>bonus P l w.2) := by unfold bonus axis Glide.divF F Q T I;fun_prop
      filter_upwards [(hc.continuousAt (x:=(0,p))).eventually_const_lt hs] with z hz he
      exact add_pos_of_nonneg_of_pos (hd.1 _) (mul_pos he hz)
    have ht : 0<amount P B l 0 p := by simpa [amount] using hd.2 p hx
    exact (((ca P B l).continuousAt (x:=(0,p))).eventually_const_lt ht).mono (fun _ h _=>h)
  have hp : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he,hq⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,fun p hp=>hq p hp he⟩
theorem Calm.edge (h : Calm P) (hp:0<amount P B l u p) (hc:cone P p) (hn:p≠0) :
    ∀ᶠ z:ℝ×Plane in 𝓝 (0,p),0<z.1 → 0<amount P B l u z.2 → cone P z.2 → z.2≠(1,0) → 0<value P B l u z := by
  rcases eq_or_ne p.2 0 with hy|hy
  · have hv:=Glide.axis P h.pos hc hn hy
    have ht : Continuous (fun z : ℝ×Plane=>(P,z.2,extra P z.2)):=by have:=ce P;fun_prop
    filter_upwards [(ht.tendsto (0,p)).eventually (open_complete.eventually_mem hv)] with z hz he hs hh hn
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hs.le)
      (mul_pos he ((hz.pass hh).resolve_right (fun e=>hn e.2)))
  have hv : 0<value P B l u (0,p):=by simpa [value,main] using mul_pos (sq_pos_of_ne_zero hy) hp
  exact (cv.continuousAt.eventually_const_lt hv).mono (fun _ h _ _ _ _=>h)

theorem Calm.out (h : Calm P) (hh : Pass P B l) :
    ∃V:Plane→Plane, vertical P (V (1,0)) ∧ ContDiffAt ℝ 1 V (1,0) ∧ ∀p∈storm P,checked P (E B) V p := by
  obtain ⟨u,hu⟩ := h.enough hh
  have hy : ∀ᶠ e in 𝓝 (0:ℝ),∀ x∈storm P,0<e → 0<amount P B l u x → cone P x → x≠(1,0) → 0<value P B l u (e,x) :=
    (storm_compact h.high).eventually_forall_of_forall_eventually fun _ hx=>
      h.edge (hu _ hx) (sky_angle (storm_sub hx)) (h.ne hx)
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he,hv⟩ := (hpos.and (hy.filter_mono nhdsWithin_le_nhds)).exists
  have hs {x : Plane} (hx : den P x≠0) : ContDiffAt ℝ 1 (lift P B l u e) x :=
    (smooth P B l u hx).add ((sc P).contDiffAt.const_smul e)
  have ha : vertical P (lift P B l u e (1,0)) := by
    rw [lift,peg,zero_add]
    simpa [Glide.lift,Glide.peg] using Glide.vert P h.pos he
  refine ⟨_,ha,hs (den_peg h.pos),fun x hx=>?_⟩
  have hz:=h.free hx
  refine ⟨hs hz,?_⟩
  rcases eq_or_ne x (1,0) with rfl|hr
  · rw [peg_reaction];exact ha.corner h.pos
  left
  have hh:=hv _ hx he (hu _ hx) (sky_angle (storm_sub hx)) hr
  unfold value at hh
  rw [←djet P B l u hz] at hh
  rw [lifted P B l u hz]
  unfold wedge at *
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [hh]

end Chambers.Sct.Hold.Isle