import RichDisk261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine Dulac
variable {P : Base} {c : ℝ} {K : Set Plane} {p : Plane}
theorem eigen.blocks (h : eigen P c) (ha : 0<P.a) (hc : P.cubic c≠0)
    (hk : Guard P.W K) (hp : p∈closure (inner K)) : p.1-c*p.2≤1 := by
  have he : c≠0 := by rintro rfl;unfold eigen at h;linarith only [h,ha]
  let y:=fun μ:ℝ=>c*(μ*(P.h-P.d+c)+c*P.b)
  have hz : y 1=c*P.cubic c := by unfold y Base.cubic;unfold eigen at h;linear_combination -c^2*h
  have hy : y 1≠0 := hz.symm ▸ mul_ne_zero he hc
  let M:=fun t:ℝ=>1-t*y 1
  have hc : Continuous (fun t:ℝ=>4*y 1*y (M t)-y 1*(1-M t)*(P.a+M t)^2) := by unfold M y;fun_prop
  have hb : 0<4*y 1*y (M 0)-y 1*(1-M 0)*(P.a+M 0)^2 := by
    simp only [M,zero_mul,sub_zero,sub_self,mul_zero,zero_mul,sub_zero]
    nlinarith only [sq_pos_of_ne_zero hy]
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ),pointsTo P (-(M t),c) (c*y 1) := by
    filter_upwards [self_mem_nhdsWithin,(hc.continuousAt.eventually_const_lt hb).filter_mono nhdsWithin_le_nhds] with t ht hh q hq
    let m:=M t
    have hu : 0<c^2*(1-m)*y 1 := by
      have hl:=mul_pos (mul_pos (sq_pos_of_ne_zero he) (show 0<t from ht)) (sq_pos_of_ne_zero hy)
      unfold m M;linarith only [hl]
    have hs : SecWeak.Gap (c^2*(1-m)*y 1) (y m*y 1) (c*(1-m)*(P.a+m)*y 1) :=
      ⟨hu,by change 0<4*y 1*y m-y 1*(1-m)*(P.a+m)^2 at hh;linarith only [mul_pos hu hh]⟩
    have he : (c*y 1)*R P (-m,c) q= -SecWeak.D (c^2*(1-m)*y 1) (y m*y 1) (c*(1-m)*(P.a+m)*y 1) q := by
      have h₁ : c*R P (-m,c) q= -SecWeak.D (c^2*(1-m)) (y m) (c*(1-m)*(P.a+m)) q := by
        simp [R,Angle.along,Affine.perp,hom,Base.W,SecWeak.S,SecWeak.D,y]
        unfold eigen at h
        linear_combination -c*q.1*q.2*h
      unfold SecWeak.D at h₁ ⊢
      linear_combination (y 1)*h₁
    exact he.trans_lt (neg_neg_of_pos (hs.pos hq))
  have he : Continuous (fun t:ℝ=>Dulac.V (-(M t),c) p) := by unfold Dulac.V Angle.along M;fun_prop
  have hh : 0≤Dulac.V (-(M 0),c) p := ge_of_tendsto ((he.tendsto 0).mono_left nhdsWithin_le_nhds)
    (hn.mono fun _ hh=>(hh.side hk p hp).le)
  unfold Dulac.V Angle.along M at hh;linarith only [hh]

structure Sectorial (P : Base) : Prop where
  pos : 0<P.a
  turns : ∀ c,eigen P c → P.cubic c≠0
  knot : ∀ K,Guard P.W K → ∀p∈rim K,vel P.W p=0 → p=(1,0)

theorem Sectorial.cone (h : Sectorial P) (hg : Guard P.W K) (hp : p∈closure (inner K)) : cone P p := by
  obtain ⟨hl,hr,_⟩ := colors h.pos
  exact ⟨hl.blocks h.pos (h.turns _ hl) hg hp,hr.blocks h.pos (h.turns _ hr) hg hp⟩
end Chambers.Sct.Cut