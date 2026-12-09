/* ControleElevador
 * Author: anton
 * Creation date: 03/11/2026
 */
MACHINE ControleElevador

SETS
    PORTAS = {aberta, fechada};
    DIRECOES = {subindo, descendo, parado};
    SINAIS = {nenhum, piscarDuasVezes}

VARIABLES
    andar, porta, direcao, ultimaDirecao,
    pedidosInternos, chamadasSubida, chamadasDescida,
    peso, excessoPeso,
    chaveInserida, emManutencao,
    tempoPortaAberta, avisoPortaAberta

INVARIANT
    andar : 1..5 &
    porta : PORTAS &
    direcao : DIRECOES &
    ultimaDirecao : DIRECOES &
    pedidosInternos <: 1..5 &
    chamadasSubida <: 1..4 &
    chamadasDescida <: 2..5 &
    (porta = aberta => direcao = parado) &
    peso : NAT &
    excessoPeso : BOOL &
    excessoPeso = bool(peso > 450) &
    chaveInserida : BOOL &
    emManutencao : BOOL &
    (emManutencao = TRUE => 
        direcao = parado &
        (pedidosInternos \/ 
        chamadasSubida \/ 
        chamadasDescida = {}) &
        porta = aberta) &
    tempoPortaAberta : NAT &
    avisoPortaAberta : BOOL &
    avisoPortaAberta = bool(
        porta = aberta & 
        tempoPortaAberta > 120) &
    (porta = fechada => tempoPortaAberta = 0)

INITIALISATION
    andar := 1 ||
    porta := fechada ||
    direcao := parado ||
    ultimaDirecao := parado ||
    pedidosInternos := {} ||
    chamadasSubida := {} ||
    chamadasDescida := {} ||
    peso := 0 ||
    excessoPeso := FALSE ||
    chaveInserida := FALSE ||
    emManutencao := FALSE ||
    tempoPortaAberta := 0 ||
    avisoPortaAberta := FALSE

OPERATIONS

    controlador =
    BEGIN
           
        /* GERENCIA ESTADO DE MANUTENCAO */
        IF direcao = parado &
           chaveInserida = TRUE &
           emManutencao = FALSE
        THEN
            pedidosInternos := {} ||
            chamadasSubida := {} ||
            chamadasDescida := {} ||
            emManutencao := TRUE ||
            ultimaDirecao := parado ||
            porta := aberta
   
        ELSIF emManutencao = TRUE 
        THEN
            skip
            
        /* IMPEDE FUNCIONAMENTO CASO HAJA EXCESSO DE PESO */
        ELSIF excessoPeso = TRUE
        THEN
            skip
            
        /* FECHA A PORTA ABERTA */
        ELSIF porta = aberta &
           (pedidosInternos \/ chamadasSubida \/ chamadasDescida) /= {}
        THEN
            porta := fechada ||
            tempoPortaAberta := 0 ||
            avisoPortaAberta := FALSE
            
        /* PARA E ABRE A PORTA */        
        ELSIF andar : pedidosInternos or
            (direcao /= descendo & andar : chamadasSubida) or
            (direcao /= subindo & andar : chamadasDescida)
        THEN
            direcao := parado ||
            porta := aberta ||
            tempoPortaAberta := 0 ||
            avisoPortaAberta := FALSE ||
            pedidosInternos := pedidosInternos - {andar} ||
            chamadasSubida := chamadasSubida - {andar} ||
            chamadasDescida := chamadasDescida - {andar} ||
            IF (pedidosInternos \/ chamadasSubida \/ chamadasDescida) - {andar} = {}
            THEN
                ultimaDirecao := parado
            END
            
        /* CHEGA NOVA SOLICITACAO ENQUANTO PARADO */
        ELSIF direcao = parado & porta = fechada
        THEN
            IF ultimaDirecao = subindo &
               # pedido .(
                   pedido : (pedidosInternos \/ chamadasSubida \/ chamadasDescida) &
                   pedido > andar
               )
            THEN
                direcao := subindo ||
                ultimaDirecao := subindo
                
            ELSIF ultimaDirecao = descendo &
                  # pedido .(
                      pedido : (pedidosInternos \/ chamadasSubida \/ chamadasDescida) &
                      pedido < andar
                  )
            THEN
                direcao := descendo ||
                ultimaDirecao := descendo
            ELSE
                /* ESCOLHE O EXTREMO MAIS PROXIMO QUANDO PRECISA DEFINIR DIRECAO */
                IF (pedidosInternos \/ chamadasSubida \/ chamadasDescida) /\
                       ((andar + 1)..5) /= {} &
                   (pedidosInternos \/ chamadasSubida \/ chamadasDescida) /\
                       (1..(andar - 1)) /= {}
                THEN
                    IF andar - min((pedidosInternos \/ chamadasSubida \/ chamadasDescida) /\
                                    (1..(andar - 1))) <=
                       max((pedidosInternos \/ chamadasSubida \/ chamadasDescida) /\
                                    ((andar + 1)..5)) - andar
                    THEN
                        direcao := descendo ||
                        ultimaDirecao := descendo
                    ELSE
                        direcao := subindo ||
                        ultimaDirecao := subindo
                    END
                ELSIF # pedido .(
                           pedido : (pedidosInternos \/ chamadasSubida \/ chamadasDescida) &
                           pedido > andar
                       )
                THEN
                    direcao := subindo ||
                    ultimaDirecao := subindo
                ELSIF # pedido .(
                           pedido : (pedidosInternos \/ chamadasSubida \/ chamadasDescida) &
                           pedido < andar
                       )
                THEN
                    direcao := descendo ||
                    ultimaDirecao := descendo
                ELSE
                    ultimaDirecao := parado
                END
            END
        
        /* CONTINUA SUBINDO */
        ELSIF direcao = subindo & andar < 5 &
              # pedido .(
                  pedido : (pedidosInternos \/ chamadasSubida \/ chamadasDescida) &
                  pedido > andar
              )
        THEN
            andar := andar + 1
        
        /* CONTINUA DESCENDO */
        ELSIF direcao = descendo & andar > 1 &
              # pedido .(
                  pedido : (pedidosInternos \/ chamadasSubida \/ chamadasDescida) &
                  pedido < andar
              )
        THEN
            andar := andar - 1
        
        /* PARA NO PROXIMO ANDAR APOS CANCELAMENTO TOTAL */
        ELSIF direcao = subindo & andar < 5 & 
            pedidosInternos \/ chamadasSubida \/ chamadasDescida = {}
        THEN
            andar := andar + 1 ||
            direcao := parado ||
            ultimaDirecao := parado
        ELSIF direcao = descendo & andar > 1 &
            pedidosInternos \/ chamadasSubida \/ chamadasDescida = {}
        THEN
            andar := andar - 1 ||
            direcao := parado ||
            ultimaDirecao := parado
        
        /* PARA SE NAO TIVER MAIS NENHUM PEDIDO */
        ELSE
            direcao := parado ||
            ultimaDirecao := parado
        END
    END;


    /* SOLICITACOES NO PAINEL INTERNO */
    /* ANDARES */
    sinal <-- solicitarInterno(destino) =
    PRE
        destino : 1..5 &
        (destino = andar & emManutencao = FALSE =>
         porta = fechada)
    THEN
        IF emManutencao = TRUE
        THEN
            sinal := piscarDuasVezes
        ELSE
            pedidosInternos := pedidosInternos \/ {destino} ||
            sinal := nenhum
        END 
    END;
    
    sinal <-- cancelarInterno(destino) =
    PRE
        destino : 1..5 &
        destino : pedidosInternos
    THEN
        IF card(pedidosInternos) > 1
        THEN
            pedidosInternos := pedidosInternos - {destino} ||
            sinal := nenhum
        ELSE
            sinal := piscarDuasVezes
        END
    END;
    
    /* PORTA */
    abrirPorta =
    PRE
        porta = fechada &
        direcao = parado
    THEN
        porta := aberta
    END;
    
    sinal <-- fecharPorta =
    PRE
        porta = aberta
    THEN
        IF emManutencao = TRUE
        THEN
            sinal := piscarDuasVezes
        ELSE
            porta := fechada ||
            tempoPortaAberta := 0 ||
            avisoPortaAberta := FALSE ||
            sinal := nenhum
        END
    END;

    /* SOLICITACOES EM ALGUM PAINEL EXTERNO */
    /* SUBIR */
    sinal <-- solicitarSubida(pavimento) =
    PRE
        pavimento : 1..4 &
        (pavimento = andar & emManutencao = FALSE =>
         porta = fechada)
    THEN
        IF emManutencao = TRUE
        THEN
            sinal := piscarDuasVezes
        ELSE
            chamadasSubida := chamadasSubida \/ {pavimento} ||
            sinal := nenhum
        END
    END;
    sinal <-- cancelarSubida(pavimento) =
    PRE
        pavimento : 1..4 &
        pavimento : chamadasSubida
    THEN
            chamadasSubida := chamadasSubida - {pavimento} ||
            sinal := nenhum
    END;

    /* DESCER */
    sinal <-- solicitarDescida(pavimento) =
    PRE
        pavimento : 2..5 &
        (pavimento = andar & emManutencao = FALSE =>
         porta = fechada)
    THEN
        IF emManutencao = TRUE
        THEN
            sinal := piscarDuasVezes
        ELSE
            chamadasDescida := chamadasDescida \/ {pavimento} ||
            sinal := nenhum
        END
    END;
    sinal <-- cancelarDescida(pavimento) =
    PRE
        pavimento : 2..5 &
        pavimento : chamadasDescida
    THEN
            chamadasDescida := chamadasDescida - {pavimento} ||
            sinal := nenhum
    END;
    
    
    /* CONTROLE DE PESO */
    atualizarPeso(novoPeso) =
    PRE
        novoPeso : NAT &
        porta = aberta
    THEN
        peso := novoPeso ||
        IF novoPeso > 450
        THEN
            excessoPeso := TRUE
        ELSE
            excessoPeso := FALSE
        END
    END;
    
    /* CHAVE DE MANUTENCAO */
    inserirChave =
    PRE
        chaveInserida = FALSE
    THEN
        chaveInserida := TRUE
    END;
    removerChave =
    PRE
        chaveInserida = TRUE
    THEN
        chaveInserida := FALSE ||
        emManutencao := FALSE
    END;
    
    /* VERIFICADOR DE PORTA ABERTA */
    passarTempo(segundos) =
    PRE
        segundos : NAT &
        porta = aberta &
        segundos <= MAXINT - tempoPortaAberta
    THEN
        tempoPortaAberta := tempoPortaAberta + segundos ||
        avisoPortaAberta := bool(
            tempoPortaAberta + segundos > 120)
    END;
    
    /* CONSULTAS */
    subida, descida <-- consultarChamadasExternas(pavimento) =
    PRE
        pavimento : 1..5
    THEN
        subida := bool(pavimento : chamadasSubida) ||
        descida := bool(pavimento : chamadasDescida)
    END
END
