import InletClip261
import InletBorder261

/-! It suffices that the saddle on the active side of the
    secant has positive trace. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet) {i α δ:ℝ}
def band (i α δ:ℝ):Set Space:={z|δ*z.2≤z.1.1+(1-a.u)*(a.v-1)*z.2-a.u*a.v*z.1.2+α*(z.2-i*(z.2+z.1.2))}
theorem closed_band (i α δ:ℝ):IsClosed (a.band i α δ):=isClosed_le (by fun_prop) (by fun_prop)
theorem in_band (p:Plane):Lift.up p∈a.band i α δ ↔ δ≤a.gauge i α p:=by
  have hh:=(inv_pos.mpr (Lift.speed_pos p))
  have he:(Lift.up p).1.1+(1-a.u)*(a.v-1)*(Lift.up p).2-a.u*a.v*(Lift.up p).1.2+
      α*((Lift.up p).2-i*((Lift.up p).2+(Lift.up p).1.2))=a.gauge i α p*(Lift.speed p)⁻¹:=by
    simp [Lift.spec,gauge,wall,gap];ring
  rw [band,mem_ofPred_eq,he,Lift.spec,Prod.smul_snd,smul_eq_mul,mul_one]
  exact mul_le_mul_iff_left₀ hh
theorem saddle_pos (hi:0 < i) (ht:0<a.atTrace i t):0<tr (a.F t) (point i):=
  pos_of_mul_pos_left (ht.trans_eq (a.tr_point t hi.ne').symm) hi.le
variable {a}
theorem Inner.high_det (h:a.Inner) (v:a.Valid) (t:ℝ):0<det (a.F t) (point a.w):=by
  apply pos_of_mul_pos_left _ (one_pos.trans (h.2.2.trans v.sorted.2.1)).le
  rw [a.det_at (by simp [poles]) v.unz.2.2 t]
  simp only [slope,sub_self,mul_zero,zero_add]
  exact mul_pos v.1.1 (mul_pos (sub_pos.mpr (h.2.2.trans v.sorted.2.1))
    (mul_pos (sub_pos.mpr v.sorted.2.2) (sub_pos.mpr v.sorted.2.1)))
theorem Inner.saddles (h:a.Inner) (v:a.Valid) (he:vel (a.F t) p=0) (hd:det (a.F t) p<0):
    p=point a.u ∨ p=point a.v:=by
  have hp:=v.root he
  have hr:=(a.read he).2.symm
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with e|e|e|e <;>rw [e] at hr
  · have hz:p=0:=by rw [hr];ext<;>simp [point]
    rw [hz,(a.mark _).2.2] at hd;exact (v.pos.not_gt hd).elim
  · exact .inl hr
  · exact .inr hr
  rw [hr] at hd;exact ((h.high_det v t).not_gt hd).elim
def Rising (a:Sheet) (t:ℝ):=(0<a.σ t ∧ 0<a.atTrace a.v t) ∨ (a.σ t<0 ∧ 0<a.atTrace a.u t)
theorem Rising.passive (h:a.Rising t) (v:a.Valid) (k:a.Inner):∃i,a.Passive t i ∧
    ∀p,vel (a.F t) p=0 → det (a.F t) p<0 → p≠point i → 0<tr (a.F t) p:=by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · refine ⟨_,.inl ⟨rfl,h⟩,fun p he hd hn=>?_⟩
    rw [(k.saddles v he hd).resolve_left hn]
    exact a.saddle_pos (one_pos.trans k.2.2) h'
  refine ⟨_,.inr ⟨rfl,h⟩,fun p he hd hn=>?_⟩
  rw [(k.saddles v he hd).resolve_right hn]
  exact a.saddle_pos k.1 h'
theorem Valid.rising (v:a.Valid) (k:a.Inner) (h:a.Rising t):∃S,IsClosed S ∧
    Limit.Inlet.Expands (a.F t) S ∧ ∀ᶠ s in 𝓝 t,v.route.Fits S s:=by
  obtain ⟨i,h,hj⟩:=h.passive v k
  obtain ⟨α,δ,hδ,hclip⟩:=h.clip k v
  refine ⟨a.band i α δ,a.closed_band ..,v.expands ?_,?_⟩
  · intro p he hd hm
    apply hj p he hd
    rintro rfl
    have hg:= (a.in_band (point i)).mp hm
    rw [gauge,a.chord h.either (h.index k).ne'] at hg
    simp [gap,point,(h.index k).ne'] at hg
    exact hδ.not_ge hg
  filter_upwards [hclip] with s hs x K hx _ hp
  obtain ⟨p,hp,rfl⟩:=hp
  exact (a.in_band p).mpr (hs _ hx.periodic hx.pole p hp)
theorem Valid.rising_of_seen (h:a.Valid) (k:a.Inner) (ht:t∈h.route.seen) (hq:0<a.σ t) (hv:0<a.atTrace a.v t):a.Supported:=by
  refine ⟨h,h.supported_of ht (fun r hr=>h.rising k (.inl ⟨?_,?_⟩))⟩
  · unfold σ at *;linarith only [hr.1,hq]
  unfold atTrace at *;linarith only [hr.1,hv]
def North (a:Sheet):=a.Valid ∧ a.Inner ∧ 0≤a.σ 0 ∧ 0≤a.atTrace a.v 0 ∧ a.sign<0
theorem North.supported (h:a.North):a.Supported:=by
  obtain ⟨v,k,hq,hv,hf⟩:=h
  obtain ⟨t,ht⟩:=v.weak_seen (v.attracts hf)
  have hp:0<t:=by obtain ⟨_,_,hg⟩:=ht;exact hg.ht.1
  exact v.rising_of_seen k ht (by unfold σ at *;linarith only [hq,hp]) (by unfold atTrace at *;linarith only [hv,hp])
end Sheet
end Chambers.Sct.Inlet
