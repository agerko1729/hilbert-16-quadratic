import SecConvey261

/-! A strict global turn from an angle with no later
return makes an entire neighborhood of slightly
earlier angles return-free, even without any assertion
about loops at the original angle. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair
open Node Node.Elliptic Chambers.Affine Wheel Gauge

def steer (A M : Matrix2) (P : Base) (s t : ℝ) :=
  compose (inv A) (compose (P.B t) (compose (inv (P.B s)) (compose A M)))

theorem steer_eq {A M : Matrix2} {P : Base} (h : P.Valid) (hA : determinant A≠0) (s : ℝ) :
    steer A M P s s=M := by
  rw [steer,←associate (P.B s),comp_inv _ (h.norm s).ne',id_comp,←associate,inv_comp A hA,id_comp]

theorem steer_cont (A M : Matrix2) (P : Base) (s : ℝ) : Continuous (steer A M P s) := by
  unfold steer compose act Base.B;fun_prop

theorem steer_push {A M : Matrix2} {f : Coeff} {P : Base} (h : P.Valid) {c s : ℝ}
    (he : Pushes A 0 (c • leftPair f M) (P.F s)) (t : ℝ) :
    Pushes A 0 (c • leftPair f (steer A M P s t)) (P.F t) := by
  have hm (d : ℝ) (f : Coeff) (p : Space) : pairH (d • f) p=d • pairH f p := smul_hom _ _ _ _
  refine ⟨he.nonsingular,fun z => ?_⟩
  have hu := he.action z
  rw [Base.F,leftPair_spec,hm,leftPair_spec,act_scale] at hu
  rw [Base.F,leftPair_spec,hm,leftPair_spec,act_scale,steer,act_comp,act_inv A _ he.nonsingular,
    act_comp,act_comp,act_comp,←act_scale,←act_scale,←hu,inv_act _ _ (h.norm s).ne']

namespace Base
variable {P Q : Base} {s t u v c : ℝ} {A M : Matrix2}

theorem path_vacant (w : P.Valid) (ht : t∈w.path.interval) (he : t∉w.path.seen) :
    ∀ K,¬(field (P.F t)).PeriodicOrbit K := by
  intro K hk
  obtain ⟨x,hx⟩ := w.path.crossing ht hk
  exact he ⟨x,K,hx⟩

theorem Valid.no_later (w : P.Valid) (hw : w.path.Works)
    (hd : 0<P.d) (hs : 0<s) (he : tr (P.F s) (peg 1)=0) (ht : s<t) : t∉w.path.seen := by
  obtain ⟨u,hu⟩ := hw
  have hpos : 0<tr (P.F u) (peg 1) := hu.positive
  have hu' : u<s := by
    by_contra! hn
    have hz := P.chord ⟨hs.le,hn⟩ (by simpa [Base.flow] using hd) hpos
    exact hz.ne' he
  rintro ⟨x,K,hK⟩
  have hb : 0<tr (P.F s) (peg 1) := (hu.terminal hK hu'.le ht).positive
  exact hb.ne' he

theorem Valid.uniform (w : P.Valid) (ht : t∈w.path.interval) (he : t∉w.path.seen) (hs : t<s) :
    ∀ᶠ Q in 𝓝 P, ∀ h : Q.Valid,s∉h.path.seen := by
  have hc : Tendsto (fun Q : Base => ((Q,s),(P,t))) (𝓝 P) (𝓝 ((P,s),(P,t))) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [hc.eventually (w.comparison hs)] with Q he' h
  exact Route.missing (L:=h.path) (J:=w.path) (s:=t) (t:=s) he' ht (path_vacant w ht he)

theorem Valid.turn_vacant (w : P.Valid) (z : Q.Valid) (hs : s∈w.path.interval) (ht : 0<t)
    (ht' : t≤Q.stop) (he : ∀ u, s<u → u∉w.path.seen) (hm : Ahead M (P.B s))
    (hA : 0<determinant A) (hc : 0<c) (hh : Pushes A 0 (c • leftPair P.W M) (Q.F t)) :
    ∃ v∈Ioo 0 t,∀ᶠ R in 𝓝 Q,∀ b : R.Valid,v∉b.path.seen := by
  have ha : Continuous P.B := by unfold B;fun_prop
  have hv : ∀ᶠ u in 𝓝[>] s, Ahead M (P.B u) :=
    (((tendsto_const_nhds.prodMk_nhds (ha.tendsto s)).eventually hm.near).filter_mono nhdsWithin_le_nhds)
  have hu : ∀ᶠ u in 𝓝[>] s,u∈Ioo s P.stop := Ioo_mem_nhdsGT hs.2
  obtain ⟨u,h₁,h₂⟩ := (hu.and hv).exists
  have h₃ : u∈w.path.interval := ⟨hs.1.trans h₁.1,h₁.2⟩
  have hlim : Tendsto (steer A M Q t) (𝓝[<] t) (𝓝 M) := by
    simpa only [steer_eq z hA.ne'] using ((steer_cont A M Q t).tendsto t).mono_left (nhdsWithin_le_nhds (s:=Iio t))
  have hh' : ∀ᶠ r in 𝓝[<] t,r∈Ioo 0 t := Ioo_mem_nhdsLT ht
  obtain ⟨r,hr,hr'⟩ := (hh'.and ((hlim.prodMk_nhds tendsto_const_nhds).eventually h₂.near)).exists
  have h₄ : r∈z.path.interval := ⟨hr.1,hr.2.trans_le ht'⟩
  have hn : r∉z.path.seen := by
    rintro ⟨x,K,hK⟩
    apply he u h₁.1
    exact carry_seen (steer_push z hh r) hA hc (z.path.rotor _ h₄) (z.sole r)
      hK.periodic h₃ (hr'.turn _)
  obtain ⟨v,hv,hv'⟩ := exists_between hr.2
  exact ⟨v,⟨hr.1.trans hv,hv'⟩,z.uniform h₄ hn hv⟩

end Base
end Chambers.SecPair
